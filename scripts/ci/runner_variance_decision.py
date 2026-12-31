#!/usr/bin/env python3
"""Decision pure de la garde de variance des runners (#15574 item 4).

Ce module porte la DECISION du moniteur -- la fusion du log glissant, le
calcul du seuil et la forme du signal -- sans parler a personne : ni reseau,
ni disque, ni horloge, ni journal. Un organe propose, il ne fait pas
autorite : `scripts/ci/check_runner_variance.py` collecte la fenetre
mesuree, lit le log, appelle `decide()` et applique le verdict ; le
workflow applique la decision rendue (une issue par signal, une ecriture du
log vielli sur la branche de donnees).

LE SEUIL EST UN CONTRAT, PAS UN PARAMETRE A AMELIORER
------------------------------------------------------
L'arbitrage c.5916600342 : un runner est signale quand un meme job y
depasse 3x la mediane du pool pour ce job, au moins 2 fois sur 24 h. Les
constantes ci-dessous (3x, 2 hits, 24 h) et les garde-fous (pool d'au moins
4 instances, mediane d'au moins 30 s) sont ceux de l'implementation
d'origine : les toucher change le contrat de la garde, pas son rendu.

LE COMPTE SE FAIT PAR CLE DE JOB, PAS PAR RUNNER
-------------------------------------------------
« un MEME job ... au moins 2 fois » : les instances se cumulent par CLE DE
JOB (`workflow :: job`), comme la mediane dont on les compare. Un runner
lent sur deux jobs differents n'a pas franchi le seuil : il a ete lent sur
deux jobs, ce qui est la normalite d'un runner partage. Cumuler les hits
par RUNNER produisait des signaux que le contrat ne couvre pas -- deux
faux positifs mesures sur le log reel le 2026-12-20 (#33193 : #33167 et
#33168). Le temoin qui porte ce contrat est
`scripts/tests/test_runner_variance_meme_job.py`.

LES JOBS D'ORCHESTRATION SONT HORS DU COMPARATIF
--------------------------------------------------
Un job dont la duree est un TEMPS D'ATTENTE et non un temps de calcul ne
mesure pas la vitesse d'un runner : il mesure la file. `PR gate :: PR gate`
est de ceux-la -- le job `gate:` du workflow `pr-gate.yml` attend que les
jambes constitutives se terminent (`timeout-minutes: 66`), et son auto
-annulation STARVED (#13510) le termine en CANCELLED apres vingt minutes
d'attente sans runner (#27768).

Mesure (log glissant du 2026-12-22, branche `data/runner-variance-guard`) :
la cle `PR gate :: PR gate` est lente sur CINQ runners de DEUX hotes, du
16,45 min au 33,1 min, toutes en `conclusion: cancelled` ; aucune instance
ne depasse le budget declare du job. Le signal que la garde produisait
classait donc des RUNNERS par nombre de tirages, pas par vitesse -- c'est la
file qui debordait ces deux jours-la (arbitrage du coordinateur sur #33777,
2026-12-22T19:42Z : « ce signal ne designe pas un runner lent »).

La cle exclue n'entre ni au NUMERATEUR (elle n'est jamais comptee comme
instance lente) ni au POOL (elle ne tire pas la mediane dont on compare) :
le pool est etabli PAR CLE DE JOB, si bien qu'une cle laissee au pool
formerait le sien -- sa mediane, ses instances lentes, et le signal que la
garde ne doit pas produire, alors qu'il mesure une attente de file et non
une vitesse de calcul. L'exclusion vaut aussi pour les entrees DEJA
ecrites dans le log glissant : sans cela la garde continuerait de signaler
`PR gate` pendant toute la fenetre de 24 h qui suit le deploiement.

La porte reste le seuil lui-meme : 3x, 2 hits, 24 h, pool >= 4, mediane >=
30 s. L'exclusion porte sur le PERIMETRE du comparatif (quels jobs la garde
compare entre eux), pas sur le seuil.

LE POOL EST CELUI DE LA FLOTTE SELF-HOSTED
-------------------------------------------
Meme perimetre, autre population : la garde compare un runner de la flotte a
la mediane des runners de la flotte pour la meme cle de job. Le pool ne
melange plus les runners GitHub-hosted.

Mesure (#35030 et ses soeurs #34942, #35029, #35519 -- log glissant de la
branche `data/runner-variance-guard`, les 4 entrees du 29/12 21:54Z au
30/12 20:28Z) : SEPT runners sur QUATRE hotes distincts sont signales --
`myia-po-2028-linux-docker-{1,2,3}`, `myia-po-2023-linux-docker-1`,
`myia-po-2027-linux-docker-{1,5}`, `myia-po-2025-linux-docker-1` -- sur deux
cles de job, TOUS en `conclusion: success`, ratios de 3,11 a 6,99 contre une
mediane de pool de 0,52 a 1,07 min. Aucun hote n'est singled out : le signal
suit la CLASSE de runner, pas un hote lent.

Le decoupage par etape des deux instances de #35030 (jobs 160870818840 et
160874425625, runner `myia-po-2028-linux-docker-3`) dit la meme chose : sur
2 min 08 de job, 39 s de purge du work dir (git), 21 s de checkout
(`fetch-depth: 0`), 37 s d'organes de body (API `gh`), 18 s de voie rapide
-- des ATTENTES reseau et disque, pas un temps de calcul.

Un runner hosted n'est ni le sujet de la garde ni un comparateur honnete
pour elle : l'instrument de caracterisation l'ecarte deja pour cette
raison (« elles ne disent rien de la variance du pool self-hosted »,
`characterize_runner_variance.py`). La porte reste le seuil lui-meme : 3x,
2 hits, 24 h, pool >= 4, mediane >= 30 s. Ce qui change, c'est la POPULATION
de reference.

CE QUE LE MODULE NE FAIT PAS
-----------------------------
Il ne parle a aucune issue : la recherche d'issue par titre et l'ouverture
d'issue sont dans le workflow (#31033 -- le log glissant ne vit plus dans le
corps d'une issue de suivi). Il ne parle pas non plus au disque : il rend
une decision, l'organe l'ecrit, le workflow l'applique.
"""

from __future__ import annotations

import json
from datetime import datetime, timedelta, timezone
from typing import Callable

DEFAULT_THRESHOLD = 3.0
DEFAULT_MIN_HITS = 2
DEFAULT_MIN_POOL = 4
DEFAULT_MEDIAN_FLOOR_MINUTES = 0.5
LOG_WINDOW_HOURS = 24.0

# Les cles de job (`workflow :: job`) que la garde NE COMPARE PAS entre elles.
# Le motif et la mesure sont dans la docstring du module : `PR gate :: PR gate`
# est un job d'orchestration, sa duree est une attente de file, pas un temps de
# calcul. La cle exclue n'entre ni au numerateur ni au pool.
EXCLUDED_JOB_KEYS = frozenset({"PR gate :: PR gate"})

# LE POOL DE COMPARAISON EST CELUI DE LA FLOTTE SELF-HOSTED
# -------------------------------------------------------
# Le perimetre du comparatif a change le 2026-12-30 (#35030 et ses soeurs
# #34942, #35029, #35519). La garde comparait une instance self-hosted a la
# mediane d'un pool de MEME cle de job, pool ou la mediane etait dominee par
# les runners GitHub-hosted : le seuil designait alors la CLASSE de runner,
# pas un hote lent.
#
# Mesure (log glissant de la branche `data/runner-variance-guard`, les 4
# entrees du 29/12 21:54Z au 30/12 20:28Z) : SEPT runners sur QUATRE hotes
# distincts sont signales -- myia-po-2028-linux-docker-{1,2,3},
# myia-po-2023-linux-docker-1, myia-po-2027-linux-docker-{1,5},
# myia-po-2025-linux-docker-1 -- sur deux cles de job, tous en
# `conclusion: success`, ratios de 3,11 a 6,99 contre une mediane de pool de
# 0,52 a 1,07 min. Aucun hote n'est singled out : le signal suit la classe.
#
# Le debut du decoupage par etape des deux instances de #35030 (jobs
# 160870818840 et 160874425625, runner `myia-po-2028-linux-docker-3`) dit la
# meme chose : 39 s + 21 s + 37 s + 18 s sur 2 min 08, de la purge du work dir
# (git), du checkout (`fetch-depth: 0`), des organes de body (API `gh`) et de
# la voie rapide -- des ATTENTES reseau et disque, pas un temps de calcul.
#
# Le pool se limite donc a la flotte self-hosted, celle que la garde surveille
# : l'instrument de caracterisation dit deja la meme chose -- « les jobs sans
# runner (hosted, annulees avant placement) sont ecartees : elles ne disent
# rien de la variance du pool self-hosted » (`characterize_runner_variance.py`).
# Un runner hosted n'est ni le sujet de la garde, ni un comparateur honnete
# pour elle.
#
# LE SEUIL NE BOUGE PAS : ni 3x, ni 2 hits, ni 24 h, ni pool >= 4, ni mediane
# >= 30 s. Ce qui change, c'est la POPULATION de reference.
POOL_RULE = "self-hosted-only/v2"

# Le prefixe des runners GitHub-hosted dans le nom de runner. Sert de
# REPLI quand le job ne porte pas ses labels (donnees synthetiques, anciens
# enregistrements) : le discriminant normal reste le label `self-hosted`.
HOSTED_RUNNER_PREFIX = "GitHub Actions"

# Le support durable du log glissant : une BRANCHE DE DONNEES, pas une issue.
# Une branche et un fichier versionne tiennent (durable, lisibles par un
# humain) ; un artefact de workflow expire, un cache ne dure pas, et le
# corps d'une issue de suivi ne peut jamais etre ferme sans perdre l'etat
# du garde.
DATA_BRANCH = "data/runner-variance-guard"
LOG_FILE_NAME = "runner-variance-log.json"
ISSUE_TITLE_PREFIX = "runner-variance-guard #15574"

# La derivation de l'hote physique reste la competence de l'organe de mesure
# (measure_runner_demand.host_of) : le module la recoit, il ne la devine pas.
HostOf = Callable[[object], str | None]


def _parse_timestamp(value: str) -> datetime:
    """Horodatage ISO-8601, meme regle que measure_runner_demand.parse_time.

    La suite `Z` est acceptee et le fuseau est obligatoire. Une valeur
    illisible leve une ValueError : l'appelant decide de l'ignorer ou de
    lever, le module ne decide pas seul du contrat du log.
    """
    text = value.strip()
    if text.endswith("Z"):
        text = text[:-1] + "+00:00"
    parsed = datetime.fromisoformat(text)
    if parsed.tzinfo is None:
        raise ValueError(f"horodatage sans fuseau : {value!r}")
    return parsed.astimezone(timezone.utc)


def _iso_z(value: datetime) -> str:
    """Horodatage ISO-8601 en UTC, suffixe `Z` (meme forme que l'ecriture)."""
    return value.astimezone(timezone.utc).isoformat().replace("+00:00", "Z")


def _duration_minutes(job: dict) -> float | None:
    started = job.get("started_at")
    completed = job.get("completed_at")
    if not started or not completed:
        return None
    delta = _parse_timestamp(str(completed)) - _parse_timestamp(str(started))
    minutes = delta.total_seconds() / 60.0
    return minutes if minutes > 0 else None


def _median(values: list[float]) -> float:
    ordered = sorted(values)
    mid = len(ordered) // 2
    if len(ordered) % 2:
        return ordered[mid]
    return (ordered[mid - 1] + ordered[mid]) / 2.0


def job_key(run: dict, job: dict) -> str:
    return f"{run.get('name') or '?'} :: {job.get('name') or '?'}"


def runner_class(job: dict) -> str:
    """La classe du runner qui a porte le job : `self-hosted` ou `hosted`.

    Le discriminant normal est le LABEL `self-hosted` du job : c'est ce que
    GitHub renvoie pour un runner de la flotte, et ce que la garde surveille.
    Un job sans label (donnee synthetique, ancien enregistrement) tombe sur
    le NOM du runner : les runners GitHub-hosted s'appellent `GitHub Actions
    N`, les runners de la flotte portent un nom de famille
    (`myia-ai-01-linux-docker-3`).
    """
    labels = job.get("labels") or []
    if labels:
        return "self-hosted" if "self-hosted" in {str(label).lower() for label in labels} else "hosted"
    name = str(job.get("runner_name") or "")
    return "hosted" if name.startswith(HOSTED_RUNNER_PREFIX) else "self-hosted"


def find_slow_instances(
    runs: list[dict],
    threshold: float = DEFAULT_THRESHOLD,
    min_pool: int = DEFAULT_MIN_POOL,
    median_floor_minutes: float = DEFAULT_MEDIAN_FLOOR_MINUTES,
) -> dict[str, list[dict]]:
    """Retourne {runner_name: [instances lentes]} pour la fenetre mesuree.

    Une instance est lente si sa duree depasse threshold x la mediane du pool
    pour SA cle de job (workflow :: job). Les pools trop petits (< min_pool)
    ou trop rapides (mediane < plancher) sont exclus : tripler 8 secondes de
    bruit n'est pas un signal, c'est le moyen de fabriquer un garde rouge
    permanent qu'on apprend a ignorer.

    Les cles de `EXCLUDED_JOB_KEYS` sont hors du comparatif : elles n'entrent
    ni au numerateur (aucune instance lente comptee) ni au pool (aucune
    mediane tiree d'elles).

    Le POOL et le NUMERATEUR se limitent a la flotte self-hosted
    (`POOL_RULE`) : un runner GitHub-hosted n'est ni le sujet de la garde ni
    un comparateur honnete pour elle -- sa duree mesure un runner GitHub,
    pas un runner de la flotte (#35030). Chaque instance lente porte la
    regle de pool qui l'a produite : le log glissant conserve les instances
    deja ecrites pendant 24 h, et la garde doit cesser de les signaler des
    le deploiement, pas seulement ne plus en produire.
    """
    pools: dict[str, list[tuple[float, dict, dict]]] = {}
    for run in runs:
        for job in run.get("jobs", []):
            if job.get("status") != "completed" or not job.get("runner_name"):
                continue
            if runner_class(job) != "self-hosted":
                continue
            key = job_key(run, job)
            if key in EXCLUDED_JOB_KEYS:
                continue
            minutes = _duration_minutes(job)
            if minutes is None:
                continue
            pools.setdefault(key, []).append((minutes, run, job))

    slow: dict[str, list[dict]] = {}
    for key, instances in pools.items():
        if len(instances) < min_pool:
            continue
        median = _median([m for m, _, _ in instances])
        if median < median_floor_minutes:
            continue
        for minutes, run, job in instances:
            if minutes > threshold * median:
                runner = str(job["runner_name"])
                slow.setdefault(runner, []).append({
                    "job": key,
                    "duration_minutes": round(minutes, 2),
                    "pool_median_minutes": round(median, 2),
                    "ratio": round(minutes / median, 2),
                    "conclusion": job.get("conclusion"),
                    # LA REGLE DE POOL qui a produit cette instance : elle
                    # permet a l'evaluation de distinguer une instance
                    # mesuree sous la regle courante d'une instance deja
                    # ecrite dans le log glissant sous une regle ancienne
                    # (celle-ci compare a un pool melange).
                    "pool_rule": POOL_RULE,
                    # L'OCCURRENCE du run lent : sans elle, la preuve publiee
                    # porte l'heure de la MESURE (le `ts` de l'entree de log)
                    # et deux occurrences distinctes deviennent deux lignes
                    # au meme horodatage -- inverifiables et indiscernables.
                    # Les donnees sont deja collectees par
                    # `measure_runner_demand._minimal_run` : elles etaient
                    # simplement abandonnees ici.
                    "run_id": run.get("id"),
                    "job_id": job.get("id"),
                    "started_at": job.get("started_at"),
                    "completed_at": job.get("completed_at"),
                })
    return slow


def parse_log_document(text: str) -> tuple[list[dict], dict[str, int]]:
    """Extrait le log glissant d'un document JSON.

    Retourne (entries, signaled) : les entrees horaires ET l'etat de
    signalement -- {runner: compte deja signale}. Un document illisible
    (corrompu) rend un etat VIDE : la garde repart de zero plutot que de
    planter, comme le faisait l'ancien corps d'issue.
    """
    if not text or not text.strip():
        return [], {}
    try:
        payload = json.loads(text)
    except json.JSONDecodeError:
        return [], {}
    if not isinstance(payload, dict):
        return [], {}
    entries = payload.get("entries")
    signaled = payload.get("signaled")
    return (
        entries if isinstance(entries, list) else [],
        {str(k): int(v) for k, v in signaled.items()}
        if isinstance(signaled, dict) else {},
    )


def merge_log(
    entries: list[dict],
    window_slow: dict[str, list[dict]],
    now: datetime,
    host_of: HostOf,
    window_hours: float = LOG_WINDOW_HOURS,
) -> list[dict]:
    """Fusionne le log existant avec la fenetre courante, raza 24 h.

    Une entree dont l'horodatage est illisible est IGNOREE : le log reste
    lisible, la mesure courante est conservee.
    """
    merged: dict[str, dict] = {}
    for entry in entries:
        ts = str(entry.get("ts") or "")
        if not ts:
            continue
        try:
            stamp = _parse_timestamp(ts)
        except (ValueError, TypeError):
            continue
        if now - stamp > timedelta(hours=window_hours):
            continue
        merged[ts + "|" + str(entry.get("seq", 0))] = entry
    stamp = _iso_z(now)
    entry = {
        "ts": stamp,
        "runners": {
            runner: {"host": host_of(runner), "slow": instances}
            for runner, instances in window_slow.items()
        },
    }
    merged[stamp] = entry
    return sorted(merged.values(), key=lambda e: str(e.get("ts")))


def evaluate_signals(log: list[dict], min_hits: int = DEFAULT_MIN_HITS) -> list[dict]:
    """Un runner est signale quand UN MEME job y franchit le seuil min_hits fois.

    L'arbitrage c.5916600342 (point 4) compte les instances PAR CLE DE JOB
    (`workflow :: job`), comme la mediane dont on les compare : deux
    instances lentes sur deux jobs differents ne sont pas un signal. Le
    cumule par runner d'origine franchissait le seuil sur ce seul fait --
    deux faux positifs mesures sur le log reel le 2026-12-20 (#33193).

    Le signal porte les instances des SEULES cles qui ont franchi le
    seuil : la preuve du signal est la ou le compte a ete fait.
    `hit_count` est le compte de la cle la plus forte -- le nombre de fois
    que le MEME job a franchi le seuil -- et non le total des instances du
    runner : un total melangerait des jobs et afficherait « 4 fois » la ou
    le contrat dit « 2 fois sur un meme job ».

    Les cles de `EXCLUDED_JOB_KEYS` sont ecartees ici aussi, et pas
    seulement a la collecte : les entrees DEJA ecrites dans le log glissant
    portent les instances de ces cles pendant toute la fenetre de 24 h, et
    la garde doit cesser de les signaler des le deploiement, pas seulement
    ne plus en produire.

    Meme raison pour la REGLE DE POOL (`POOL_RULE`) : une instance deja
    ecrite sous une regle ancienne a ete comparee a un pool melange
    (hosted + self-hosted). Elle est ECARTEE, comme le serait une instance
    d'une cle exclue : le log se vide de ces instances a la deployment, et
    la garde repart sur la regle courante. Une instance mesuree sous la
    regle courante porte `pool_rule`, et celle-la compte.
    """
    per_runner: dict[str, dict] = {}
    for entry in log:
        for runner, payload in (entry.get("runners") or {}).items():
            record = per_runner.setdefault(runner, {
                "runner": runner, "host": payload.get("host"), "by_job": {},
            })
            for instance in payload.get("slow", []):
                job = str(instance.get("job") or "?")
                if job in EXCLUDED_JOB_KEYS:
                    continue
                if str(instance.get("pool_rule") or "") != POOL_RULE:
                    continue
                record["by_job"].setdefault(job, []).append(
                    {"ts": entry.get("ts"), **instance})

    signals: list[dict] = []
    for record in per_runner.values():
        franchies = {job: hits for job, hits in record["by_job"].items()
                     if len(hits) >= min_hits}
        if not franchies:
            continue
        signals.append({
            "runner": record["runner"],
            "host": record["host"],
            "hits": [hit for job_hits in franchies.values() for hit in job_hits],
            "job_counts": {job: len(job_hits)
                           for job, job_hits in sorted(franchies.items())},
            "hit_count": max(len(job_hits) for job_hits in franchies.values()),
        })
    signals.sort(key=lambda r: (-r["hit_count"], r["runner"]))
    return signals


def classify_new_signals(
    signals: list[dict], signaled: dict[str, int]
) -> tuple[list[dict], list[dict]]:
    """Separe les signaux neufs en deux familles : OUVERTURE et CROISSANCE.

    Une issue NEUVE a chaque croissance du compte remplissait l'urne : un
    runner lent qui passe de 2 a 3 puis a 4 instances dans la journee
    ouvrait trois issues -- dans une semaine ou le pool d'issues est deja en
    inflation. C'est l'inverse du motif meme de #31033.

    Le contrat retenu :
    - **ouverture** : le runner n'a jamais ete signale (`signaled` ne porte
      aucun compte pour lui, ou porte 0) -- UNE issue, a la premiere
      traversee du seuil pour ce runner ;
    - **croissance** : le runner a deja ete signale et son compte AUGMENTE --
      l'issue de signal est deja ouverte, le fait se dit DEDANS, en
      commentaire sur elle.

    Le filtre par COMPTE reste le contrat de l'arbitrage : un runner dont le
    compte ne bouge pas n'est ni re-signal ni re-commente. Le compte est
    celui du job qui a franchi le seuil (le nombre de fois que le MEME job
    a depasse 3x sa mediane), pas le total des instances du runner.
    """
    ouverture: list[dict] = []
    croissance: list[dict] = []
    for signal in signals:
        deja = signaled.get(signal["runner"], 0)
        if signal["hit_count"] <= deja:
            continue
        if deja == 0:
            ouverture.append(signal)
        else:
            croissance.append(signal)
    return ouverture, croissance


def select_new_signals(signals: list[dict], signaled: dict[str, int]) -> list[dict]:
    """Filtre les signaux dont le compte a CHANGE depuis le dernier passage.

    Sans ce filtre, un runner a N instances lentes serait re-signe a chaque
    passage (jusqu'a 12 commentaires identiques par jour) tant que ses
    instances restent dans la fenetre de 24 h : le compte ne change pas, il
    n'y a rien de neuf a dire. Le delta se joue sur le COMPTE, critere de
    l'arbitrage -- et un runner qui tombe sous le seuil perd son etat
    (absent des signaux courants, il ne reste pas dans l'etat ecrit) : une
    re-accumulation le re-signale.

    C'est l'UNION des deux familles d'`classify_new_signals` (ouverture +
    croissance) : le filtre ne change pas, seule la REPARTITION entre
    « ouvrir une issue » et « commenter l'issue ouverte » est nouvelle.
    """
    ouverture, croissance = classify_new_signals(signals, signaled)
    return ouverture + croissance


def next_signaled(signals: list[dict]) -> dict[str, int]:
    """Etat de signalement a persister apres ce passage.

    Un runner absent des signaux courants n'y figure pas : son compte est
    retombe sous le seuil, son historique de signalement ne le suit pas.
    """
    return {s["runner"]: s["hit_count"] for s in signals}


def render_log_document(log: list[dict], signaled: dict[str, int]) -> str:
    """Rend le log glissant : le document JSON ecrit sur la branche de donnees.

    Le format est celui de l'ancien corps d'issue (meme charge utile, meme
    rendu) : le fichier remplace le corps, il ne le double pas.
    """
    return json.dumps(
        {"entries": log, "signaled": signaled}, ensure_ascii=False, indent=1)


def issue_title(signal: dict) -> str:
    """Titre de l'issue de signal : il nomme le runner et son hote."""
    return (f"{ISSUE_TITLE_PREFIX} : runner lent {signal['runner']} "
            f"(hote {signal['host']})")


def _hits_par_job(signal: dict) -> dict[str, list[dict]]:
    """Les instances du signal, groupees par cle de job.

    Le groupe vient des instances elles-memes : le rendu ne depend d'aucun
    champ derive, et reste correct meme sur un signal construit a la main.
    """
    par_job: dict[str, list[dict]] = {}
    for hit in signal.get("hits", []):
        par_job.setdefault(str(hit.get("job") or "?"), []).append(hit)
    return par_job


def _occurrence_label(hit: dict, repo: str | None = None) -> str:
    """La reference LOCALE de l'occurrence citee par la preuve.

    L'instance lente porte l'occurrence du run (`started_at`,
    `completed_at`, `run_id`, `job_id`) : c'est elle qui rend la preuve
    verifiable a la source (le run se trouve dans l'UI Actions) et qui
    distingue deux occurrences distinctes d'un meme passage de mesure.

    Une entree de log anterieure au deploiement ne porte pas ces champs :
    le rendu le dit plutot que d'inventer une heure.
    """
    started = hit.get("started_at")
    completed = hit.get("completed_at")
    if not started and not completed:
        return "occurrence inconnue (entree de log anterieure au deploiement)"
    if started and completed:
        fenetre = f"{started} -> {completed}"
    else:
        fenetre = str(started or completed)
    run_id = hit.get("run_id")
    job_id = hit.get("job_id")
    if not run_id:
        return f"occurrence {fenetre}"
    if repo:
        lien = f"https://github.com/{repo}/actions/runs/{run_id}"
        if job_id:
            lien += f"/job/{job_id}"
        return f"occurrence {fenetre} ([run {run_id}]({lien}))"
    ids = f"run {run_id}" + (f", job {job_id}" if job_id else "")
    return f"occurrence {fenetre} ({ids})"


def render_issue_body(signal: dict, repo: str | None = None) -> str:
    """Rend le corps de l'issue de signal : runner, hote et extrait du log.

    L'extrait du log est la liste des instances lentes qui ont franchi le
    seuil (occurrence, job, duree, mediane du pool, ratio, conclusion),
    groupe par cle de job : le compte porte sur UN job, le corps le dit.

    Chaque ligne cite l'OCCURRENCE du run lent (fenetre de debut/fin, et le
    run quand on le sait) ; l'heure du passage de mesure est reprise a part,
    explicitement etiquettee : sans elle, deux occurrences distinctes
    s'affichaient au meme horodatage -- inverifiables et indiscernables.
    """
    par_job = _hits_par_job(signal)
    lines = [
        f"## SIGNAL {signal['runner']} (hote {signal['host']})",
        "",
        f"Seuil franchi : {signal['hit_count']} instance(s) sur un MEME job "
        f"(>= 3x la mediane du pool pour ce job) sur 24 h.",
        "",
    ]
    for job, hits in sorted(par_job.items()):
        lines.append(f"- job `{job}` : {len(hits)} instance(s)")
    lines.append("")
    for job, hits in sorted(par_job.items()):
        for hit in hits:
            lines.append(
                f"- {_occurrence_label(hit, repo)} -- {job} : "
                f"{hit.get('duration_minutes')} min vs mediane "
                f"{hit.get('pool_median_minutes')} min "
                f"(x{hit.get('ratio')}, conclusion: {hit.get('conclusion')}) "
                f"-- mesuree a {hit.get('ts')}"
            )
    lines += [
        "",
        "Garde advisory (#15574 item 4) : aucun retrait automatique -- le "
        "retrait reste au proprietaire de l'hote.",
        "",
        f"Log glissant : branche `{DATA_BRANCH}`, fichier "
        f"`{LOG_FILE_NAME}` (fenetre de 24 h).",
    ]
    return "\n".join(lines)


def render_comment_body(signal: dict, previous_count: int,
                        repo: str | None = None) -> str:
    """Rend le commentaire de CROISSANCE : le compte a bouge, l'issue reste.

    L'issue de signal porte un TITRE STABLE (le runner et son hote) : la
    croissance du compte se dit DEDANS, en commentaire, pas dans une issue
    neuve -- une issue neuve par croissance remplissait l'urne (#31033).

    Les occurrences citees portent la meme reference que le corps d'issue :
    l'occurrence du run lent, et l'heure de mesure separee.
    """
    par_job = _hits_par_job(signal)
    lines = [
        f"## CROISSANCE {signal['runner']} (hote {signal['host']})",
        "",
        f"Le compte passe de {previous_count} a {signal['hit_count']} instances "
        f"sur un MEME job (>= 3x la mediane du pool pour ce job) sur 24 h.",
        "",
    ]
    for job, hits in sorted(par_job.items()):
        lines.append(f"- job `{job}` : {len(hits)} instance(s)")
    lines.append("")
    for job, hits in sorted(par_job.items()):
        for hit in hits:
            lines.append(
                f"- {_occurrence_label(hit, repo)} -- {job} : "
                f"{hit.get('duration_minutes')} min vs mediane "
                f"{hit.get('pool_median_minutes')} min "
                f"(x{hit.get('ratio')}, conclusion: {hit.get('conclusion')}) "
                f"-- mesuree a {hit.get('ts')}"
            )
    lines += [
        "",
        "Le signal est deja ouvert : cette croissance se dit ici, elle n'ouvre "
        "pas une issue neuve (le pool d'issues ne doit pas gonfler -- #31033).",
        "",
        f"Log glissant : branche `{DATA_BRANCH}`, fichier "
        f"`{LOG_FILE_NAME}` (fenetre de 24 h).",
    ]
    return "\n".join(lines)


def decide(
    runs: list[dict],
    prior_log_text: str,
    now: datetime,
    host_of: HostOf,
    threshold: float = DEFAULT_THRESHOLD,
    min_pool: int = DEFAULT_MIN_POOL,
    median_floor_minutes: float = DEFAULT_MEDIAN_FLOOR_MINUTES,
    min_hits: int = DEFAULT_MIN_HITS,
    window_hours: float = LOG_WINDOW_HOURS,
    repo: str | None = None,
) -> dict:
    """Rend la decision du moniteur pour une fenetre mesuree et un log lu.

    Le verdict porte ce que l'organe doit ecrire (le log vielli) et ce que
    le workflow doit faire (les issues de signal ET les commentaires de
    croissance). Sans signal nouveau, les deux listes sont VIDES : rien
    n'est a ouvrir, rien n'est a commenter, et le log n'est ecrit que pour
    vieillir.

    Deux familles, deux gestes : une issue NEUVE a la premiere traversee du
    seuil pour un runner, puis un COMMENTAIRE sur l'issue deja ouverte quand
    son compte croit (une issue neuve par croissance remplissait l'urne).
    """
    entries, signaled = parse_log_document(prior_log_text or "")
    window_slow = find_slow_instances(
        runs, threshold=threshold, min_pool=min_pool,
        median_floor_minutes=median_floor_minutes,
    )
    log = merge_log(entries, window_slow, now, host_of, window_hours=window_hours)
    all_signals = evaluate_signals(log, min_hits=min_hits)
    ouverture, croissance = classify_new_signals(all_signals, signaled)
    return {
        "runs_measured": len(runs),
        "window_slow_runners": sorted(window_slow),
        "log_entries": len(log),
        "signals": ouverture + croissance,
        "all_signals": all_signals,
        "log_document": render_log_document(log, next_signaled(all_signals)),
        "issues": [
            {
                "runner": signal["runner"],
                "host": signal["host"],
                "hit_count": signal["hit_count"],
                "title": issue_title(signal),
                "body": render_issue_body(signal, repo),
            }
            for signal in ouverture
        ],
        "comments": [
            {
                "runner": signal["runner"],
                "host": signal["host"],
                "hit_count": signal["hit_count"],
                "previous_count": signaled.get(signal["runner"], 0),
                "title": issue_title(signal),
                "body": render_comment_body(
                    signal, signaled.get(signal["runner"], 0), repo),
            }
            for signal in croissance
        ],
        "advisory": True,
    }
