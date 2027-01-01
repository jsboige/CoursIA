#!/usr/bin/env python3
"""Temoin d'equivalence du calcul de variance (#31033).

Le support du log glissant a change (le corps de l'issue de suivi est
remplace par une branche de donnees) et la decision a change de forme (un
module pur la rend, l'organe l'applique). Le SEUIL, lui, est un CONTRAT :
un runner est signale quand un meme job y depasse 3x la mediane du pool,
au moins 2 fois sur 24 h.

Ce fichier est le temoin : il CONTIENT une copie figee du calcul de
reference et le compare, scenario par scenario, au module pur qui le
remplace. Meme log, meme mesure, meme signal -- compares au CARACTERE pres :
le document de log ecrit, les signaux de la fenetre, et les signaux nouveaux
du passage.

La copie figee est verifiee par son empreinte : un temoin qui derive du
code vivant ne peut plus valider un ecart. Ses constantes lui sont
propres : si le module pur change le seuil, la comparaison le dit au lieu
de suivre le changement.

LA COPIE FIGEE A ETE RE-ELEVEE LE 2026-12-20 (#33193)
------------------------------------------------------
Sa premiere version reproduisait le calcul de `scripts/ci/check_runner_variance.py`
a la base 0f245c44dd, qui CUMULAIT les instances lentes par RUNNER. Ce
compte contredisait l'arbitrage c.5916600342 (point 4) -- « un **meme job**
... au moins **2 fois sur 24 h** » -- et produisait des signaux que le
contrat ne couvre pas : #33167 et #33168, ouverts le 2026-12-20T09:47Z sur
des hotes d'autres lanes pour des runners lents UNE fois par job (mesure
sur le log reel de la branche de donnees, citee dans
`scripts/tests/test_runner_variance_meme_job.py`).

La copie porte donc desormais la reference CONFORME AU CONTRAT (compte par
cle de job) et son empreinte est re-epinglee. Ce n'est pas un accident :
c'est la decision de changer le calcul que le fichier documente, et le
temoin neuf porte la preuve que le calcul respecte l'arbitrage.

LA COPIE FIGEE A ETE RE-ELEVEE LE 2026-12-22 (#33777)
------------------------------------------------------
Le perimetre du comparatif a change : la cle `PR gate :: PR gate` en est
exclue. Son job attend que les jambes constitutives se terminent -- sa
duree est une attente de file, pas un temps de calcul (arbitrage du
coordinateur sur #33777, 2026-12-22T19:42Z). Mesure : la cle est lente sur
CINQ runners de DEUX hotes, du 16,45 min au 33,1 min, toutes en
`cancelled`, et le signal qu'elle produisait classait des runners par
nombre de tirages.

La copie porte donc desormais cette exclusion, et un scenario `PR gate`
est compare des deux cotes. Le seuil, lui, n'a pas bouge : ni 3x, ni 2
hits, ni 24 h, ni pool >= 4, ni mediane >= 30 s.

LA COPIE FIGEE A ETE RE-ELEVEE LE 2026-12-30 (#35030)
------------------------------------------------------
La POPULATION de reference a change : le pool de comparaison et le numerateur
se limitent a la flotte self-hosted. Un runner GitHub-hosted n'est ni le
sujet de la garde ni un comparateur honnete pour elle.

Mesure (log glissant de la branche `data/runner-variance-guard`, les 4
entrees du 29/12 21:54Z au 30/12 20:28Z) : SEPT runners sur QUATRE hotes
distincts signales -- `myia-po-2028-linux-docker-{1,2,3}`,
`myia-po-2023-linux-docker-1`, `myia-po-2027-linux-docker-{1,5}`,
`myia-po-2025-linux-docker-1` -- sur deux cles de job, tous en
`conclusion: success`, ratios de 3,11 a 6,99 contre une mediane de pool de
0,52 a 1,07 min. Aucun hote n'est singled out : le signal suivait la CLASSE
de runner, pas un hote lent.

La copie porte donc desormais le pool self-hosted, la REGLE DE POOL portee
par l'instance lente, et l'ecarte des instances deja ecrites sous une regle
ancienne. Le seuil, lui, n'a pas bouge : ni 3x, ni 2 hits, ni 24 h, ni pool
>= 4, ni mediane >= 30 s.

CE QUI N'EST PAS COMPARABLE
----------------------------
Une entree de log dont l'horodatage est illisible : l'ancien code levait
(l'erreur de l'organe reseau, qui n'est pas une ValueError et n'etait donc
pas attrapee), le module pur l'ignore et poursuit -- le log reste lisible,
la mesure courante est conservee. C'est le seul ecart, et il porte sur une
entree CORROMPUE, pas sur le calcul du seuil.
"""

from __future__ import annotations

import hashlib
import json
import sys
from datetime import datetime, timedelta, timezone
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(REPO_ROOT / "scripts" / "ci"))

import runner_variance_decision as decision  # noqa: E402
from measure_runner_demand import host_of, iso_z, parse_time  # noqa: E402

LOG_BLOCK_TAG = "variance-guard-log"

# Les constantes du contrat, propriete de la copie figee : le module pur
# doit les porter a l'identique (verifie par un test de ce fichier).
DEFAULT_THRESHOLD = 3.0
DEFAULT_MIN_HITS = 2
DEFAULT_MIN_POOL = 4
DEFAULT_MEDIAN_FLOOR_MINUTES = 0.5
LOG_WINDOW_HOURS = 24.0

# Les cles de job que le comparatif NE RETIENT PAS (re-elevee #33777).
EXCLUDED_JOB_KEYS = frozenset({"PR gate :: PR gate"})

# La POPULATION de reference du comparatif (re-elevee le 2026-12-30,
# #35030) : le pool se limite a la flotte self-hosted. Le seuil, lui, ne
# bouge pas -- ni 3x, ni 2 hits, ni 24 h, ni pool >= 4, ni mediane >= 30 s.
POOL_RULE = "self-hosted-only/v2"
HOSTED_RUNNER_PREFIX = "GitHub Actions"

# Empreinte de la copie figee ci-dessous. Toute retouche du temoin doit
# passer par une decision de changer le calcul, jamais par un accident.
# Re-epinglee le 2026-12-20 : la copie conforme au contrat (#33193).
# Re-epinglee le 2026-12-22 : la copie porte l'exclusion de `PR gate` (#33777).
# Re-epinglee le 2026-12-23 : la copie porte l'OCCURRENCE des runs lents
# (#34131). Le SEUIL est inchange -- seule la charge utile de la preuve
# change : l'instance lente conserve desormais le run, le job et la fenetre
# de debut/fin, pour que la preuve publiee soit localisable et que deux
# occurrences distinctes ne s'affichent pas au meme horodatage.
# Re-epinglee le 2026-12-30 : la copie porte le POOL SELF-HOSTED (#35030) --
# meme POPULATION de reference des deux cotes, meme regle de pool portee par
# l'instance lente, meme ecarte des instances ecrites sous une regle
# ancienne. Le SEUIL est toujours inchange.
EMPREINTE_FIGEE = "349595a0ce734fae0ec6524f9a6bca1cc78cf5892e6488f409671e64a9e2cdd6"

# --- COPIE FIGEE DU CALCUL DE REFERENCE (0f245c44dd, re-elevee #33193, -----
# --- puis #33777, puis #34131) ----------------------------------------------
# Ce bloc est l'IMPLEMENTATION DE REFERENCE : il ne doit plus changer. Il est
# ecrit tel quel, extrait de l'organe avant la migration du log -- puis
# re-eleve le 2026-12-20 pour compter les instances par cle de job, comme
# l'arbitrage c.5916600342 (point 4) l'ecrit ; puis re-eleve le 2026-12-22
# pour exclure du comparatif la cle `PR gate :: PR gate` (#33777) ; puis
# re-eleve le 2026-12-23 pour que l'instance lente porte l'OCCURRENCE du run
# (#34131) -- le calcul du seuil, lui, ne bouge pas.
# >>> DEBUT COPIE FIGEE
def _duration_minutes(job: dict) -> float | None:
    started = job.get("started_at")
    completed = job.get("completed_at")
    if not started or not completed:
        return None
    delta = parse_time(str(completed)) - parse_time(str(started))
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
    """RE-ELEVEE 2026-12-30 (#35030) : la classe du runner qui a porte le job.

    Le discriminant normal est le label `self-hosted` ; sans label, on
    tombe sur le nom du runner (`GitHub Actions N` = hosted, un nom de
    famille = self-hosted).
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
    """
    pools: dict[str, list[tuple[float, dict, dict]]] = {}
    for run in runs:
        for job in run.get("jobs", []):
            if job.get("status") != "completed" or not job.get("runner_name"):
                continue
            # RE-ELEVEE 2026-12-30 (#35030) : le pool et le numerateur se
            # limitent a la flotte self-hosted. Le calcul du seuil est
            # INCHANGE ; seule la POPULATION de reference change.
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
                    # RE-ELEVEE 2026-12-30 (#35030) : l'instance porte la REGLE
                    # DE POOL qui l'a produite. Elle permet a l'evaluation de
                    # distinguer une instance mesuree sous la regle courante
                    # d'une instance deja ecrite sous une regle ancienne.
                    "pool_rule": POOL_RULE,
                    # RE-ELEVEE 2026-12-23 (#34131) : l'instance porte l'OCCURRENCE
                    # du run lent (run, job, debut, fin). Le calcul du seuil est
                    # INCHANGE : seuls les champs de preuve changent.
                    "run_id": run.get("id"),
                    "job_id": job.get("id"),
                    "started_at": job.get("started_at"),
                    "completed_at": job.get("completed_at"),
                })
    return slow


def parse_log_body(body: str) -> tuple[list[dict], dict[str, int]]:
    """Extrait le log JSON du corps de l'issue (bloc ```variance-guard-log).

    Retourne (entries, signaled) : les entrees horaires ET l'etat de
    signalement -- {runner: compte deja poste}. Un corps d'ancien format
    (sans cle ``signaled``) rend un etat vide : la garde signalera une
    premiere fois, puis passera en delta.
    """
    tag = f"```{LOG_BLOCK_TAG}"
    if tag not in body:
        return [], {}
    chunk = body.split(tag, 1)[1].split("```", 1)[0].strip()
    try:
        payload = json.loads(chunk)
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
    window_hours: float = LOG_WINDOW_HOURS,
) -> list[dict]:
    """Fusionne le log existant avec la fenetre courante, raza 24 h."""
    merged: dict[str, dict] = {}
    for entry in entries:
        ts = str(entry.get("ts") or "")
        if not ts:
            continue
        try:
            stamp = parse_time(ts)
        except (ValueError, TypeError):
            continue
        if now - stamp > timedelta(hours=window_hours):
            continue
        merged[ts + "|" + str(entry.get("seq", 0))] = entry
    stamp = iso_z(now)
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

    Le compte se fait PAR CLE DE JOB, comme l'arbitrage c.5916600342
    (point 4) l'ecrit : « un runner est signale quand un meme job y depasse
    3x la mediane du pool pour ce job, au moins 2 fois sur 24 h ».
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
                # RE-ELEVEE 2026-12-30 (#35030) : une instance deja ecrite
                # sous une regle de pool ancienne a ete comparee a un pool
                # melange (hosted + self-hosted) : elle est ECARTEE. Le
                # calcul du seuil est INCHANGE.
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


def select_new_signals(signals: list[dict], signaled: dict[str, int]) -> list[dict]:
    """Filtre les signaux dont le compte a CHANGE depuis le dernier passage.

    Sans ce filtre, un runner a N instances lentes serait re-signe a chaque
    passage (jusqu'a 12 commentaires identiques par jour) tant que ses
    instances restent dans la fenetre de 24 h : le compte ne change pas, il
    n'y a rien de neuf a dire. Le delta se joue sur le COMPTE, critere de
    l'arbitrage -- et un runner qui tombe sous le seuil perd son etat
    (absent des signaux courants, il ne reste pas dans ``next_signaled``) :
    une re-accumulation le re-signale.
    """
    return [s for s in signals if s["hit_count"] > signaled.get(s["runner"], 0)]


def next_signaled(signals: list[dict]) -> dict[str, int]:
    """Etat de signalement a persister apres ce passage.

    Un runner absent des signaux courants n'y figure pas : son compte est
    retombe sous le seuil, son historique de signalement ne le suit pas.
    """
    return {s["runner"]: s["hit_count"] for s in signals}


def render_log_body(log: list[dict], signaled: dict[str, int]) -> str:
    payload = json.dumps(
        {"entries": log, "signaled": signaled}, ensure_ascii=False, indent=1)
    return f"```{LOG_BLOCK_TAG}\n{payload}\n```"

# <<< FIN COPIE FIGEE


# --- Les scenarios compares --------------------------------------------------

NOW = datetime(2026, 12, 7, 18, 0, 0, tzinfo=timezone.utc)
BASE = datetime(2026, 12, 7, 17, 0, 0, tzinfo=timezone.utc)


def _job(name: str, runner: str | None, minutes: float) -> dict:
    started = BASE
    return {
        "name": name,
        "status": "completed",
        "conclusion": "success",
        "started_at": started.strftime("%Y-%m-%dT%H:%M:%SZ"),
        "completed_at": (started + timedelta(minutes=minutes)).strftime(
            "%Y-%m-%dT%H:%M:%SZ"),
        "runner_name": runner,
    }


def _run(jobs: list[dict]) -> dict:
    return {"name": "CI", "jobs": jobs}


def _pr_gate_run(runner: str, minutes: float) -> dict:
    """Un run `PR gate` et son job `PR gate` : la cle `PR gate :: PR gate`."""
    started = BASE
    return {
        "name": "PR gate",
        "jobs": [{
            "name": "PR gate",
            "status": "completed",
            "conclusion": "cancelled",
            "started_at": started.strftime("%Y-%m-%dT%H:%M:%SZ"),
            "completed_at": (started + timedelta(minutes=minutes)).strftime(
                "%Y-%m-%dT%H:%M:%SZ"),
            "runner_name": runner,
        }],
    }


def _fenetre(lent: str | None = None, minutes_lent: float = 7.0,
             minutes_rapide: float = 2.0, taille: int = 4) -> dict:
    """Une fenetre mesuree : un runner lent au-dela de 3x la mediane du pool."""
    jobs = []
    for index in range(taille):
        runner = lent if (lent and index == 1) else f"pool-{index}"
        duree = minutes_lent if (lent and index == 1) else minutes_rapide
        jobs.append(_job("tests", runner, duree))
    return _run(jobs)


def _log_legacy(fenetre: dict, now: datetime) -> str:
    """Ecrit le log comme l'ancien organe l'ecrivait (corps de l'issue)."""
    entries = merge_log([], find_slow_instances([fenetre]), now)
    signaled = next_signaled(evaluate_signals(entries))
    return render_log_body(entries, signaled)


def _document_depuis_corps(corps: str) -> str:
    """Le document de la branche de donnees : le meme contenu, hors cloture."""
    return corps.split(LOG_BLOCK_TAG, 1)[1].split("```", 1)[0].strip()


def _comparer(nom: str, corps: str, runs: list[dict], now: datetime) -> None:
    """Le meme log et la meme mesure : l'ancien et le nouveau calcul."""
    ancien_entries, ancien_signaled = parse_log_body(corps)
    ancien_slow = find_slow_instances(runs)
    ancien_log = merge_log(ancien_entries, ancien_slow, now)
    ancien_tous = evaluate_signals(ancien_log)
    ancien_nouveaux = select_new_signals(ancien_tous, ancien_signaled)
    ancien_document = render_log_body(ancien_log, next_signaled(ancien_tous))

    document = _document_depuis_corps(corps)
    verdict = decision.decide(runs, document, now, host_of)

    # Le log lu et le log ecrit sont les memes des deux cotes.
    assert verdict["log_document"] == _document_depuis_corps(ancien_document), (
        f"{nom} : le document de log ecrit differe")
    # Les signaux sont les memes, au caractere pres.
    assert json.dumps(verdict["all_signals"], ensure_ascii=False) == json.dumps(
        ancien_tous, ensure_ascii=False), f"{nom} : les signaux different"
    assert json.dumps(verdict["signals"], ensure_ascii=False) == json.dumps(
        ancien_nouveaux, ensure_ascii=False), (
        f"{nom} : les nouveaux signaux different")


def _scenarios() -> list[tuple[str, str, list[dict], datetime]]:
    """Les scenarios compares, du plus vide au plus charge."""
    vide = "```variance-guard-log\n" + json.dumps(
        {"entries": [], "signaled": {}}, ensure_ascii=False, indent=1) + "\n```"
    return [
        ("log vide", vide, [_fenetre("pool-1")], NOW),
        ("un seul passage", vide, [_fenetre("pool-1")], NOW),
        ("seuil franchi", vide, [_fenetre("pool-1"), _fenetre("pool-1")], NOW),
        ("seuil non franchi", vide,
         [_run([_job("tests", "pool-1", 4.0), _job("tests", "pool-0", 2.0),
                _job("tests", "pool-2", 2.0), _job("tests", "pool-3", 2.0)])],
         NOW),
        ("pool trop petit", vide,
         [_run([_job("tests", "pool-1", 30.0), _job("tests", "pool-0", 2.0),
                _job("tests", "pool-2", 2.0)])],
         NOW),
        ("mediane trop basse", vide,
         [_run([_job("lint", "pool-1", 0.4), _job("lint", "pool-0", 0.1),
                _job("lint", "pool-2", 0.1), _job("lint", "pool-3", 0.1)])],
         NOW),
        ("log corrompu", "```variance-guard-log\n{entries: [\n```",
         [_fenetre("pool-1")], NOW),
        ("document non objet", "```variance-guard-log\n[1, 2, 3]\n```",
         [_fenetre("pool-1")], NOW),
        ("deux runners, deux hotes", vide,
         [_run([_job("tests", "hostA-1", 9.0), _job("tests", "hostA-0", 2.0),
                _job("tests", "hostA-2", 2.0), _job("tests", "hostB-1", 8.0),
                _job("tests", "hostB-0", 2.0), _job("tests", "hostB-2", 2.0)])],
         NOW),
        ("compte croissant", vide,
         [_fenetre("pool-1"), _fenetre("pool-1"), _fenetre("pool-1")], NOW),
        # `PR gate` : la cle exclue du comparatif (#33777). Les deux instances
        # lentes sont sur le meme runner et depassent 3x la mediane du pool --
        # sans l'exclusion, elles seraient un signal.
        ("pr gate hors du comparatif", vide,
         [_pr_gate_run("waiter-1", 1.9), _pr_gate_run("waiter-2", 2.2),
          _pr_gate_run("waiter-3", 2.5), _pr_gate_run("waiter-4", 3.0),
          _pr_gate_run("waiter-8", 20.3), _pr_gate_run("waiter-8", 31.8)],
         NOW),
        ("pr gate et job calcule melanges", vide,
         [_pr_gate_run("waiter-8", 20.3), _pr_gate_run("waiter-8", 31.8),
          _fenetre("pool-1")],
         NOW),
    ]


def _scenarios_avec_log_precedent() -> list[tuple[str, str, list[dict], datetime]]:
    """Les scenarios ou le log precedent est deja ecrit."""
    corps = _log_legacy(_fenetre("pool-1"), NOW - timedelta(hours=2))
    corps_veuf = _log_legacy(_fenetre("pool-1"), NOW - timedelta(hours=25))
    return [
        ("log precedent, signal deja pose", corps, [_fenetre("pool-1")], NOW),
        ("log precedent, compte constant", corps,
         [_fenetre("pool-1")], NOW + timedelta(minutes=30)),
        ("entree perimee de plus de 24 h", corps_veuf, [], NOW),
        ("entree perimee et courante", corps_veuf, [_fenetre("pool-1")], NOW),
    ]


# --- Les tests ---------------------------------------------------------------


def test_la_copie_figee_est_intacte():
    """Le temoin ne derive pas du code vivant : son empreinte est figee."""
    source = Path(__file__).read_text(encoding="utf-8")
    bloc = source.split("# >>> DEBUT COPIE FIGEE", 1)[1].split(
        "# <<< FIN COPIE FIGEE", 1)[0]
    assert hashlib.sha256(bloc.encode("utf-8")).hexdigest() == EMPREINTE_FIGEE, (
        "la copie figee du calcul d'origine a ete modifiee : le temoin ne "
        "vaut plus rien")


def test_le_seuil_est_inchange():
    """Les constantes du contrat sont celles du calcul d'origine.

    Le module pur les porte : si quelqu'un les touche, ce test le dit
    avant que la comparaison des scenarios ne le dise autrement.
    """
    assert decision.DEFAULT_THRESHOLD == DEFAULT_THRESHOLD
    assert decision.DEFAULT_MIN_HITS == DEFAULT_MIN_HITS
    assert decision.DEFAULT_MIN_POOL == DEFAULT_MIN_POOL
    assert decision.DEFAULT_MEDIAN_FLOOR_MINUTES == DEFAULT_MEDIAN_FLOOR_MINUTES
    assert decision.LOG_WINDOW_HOURS == LOG_WINDOW_HOURS
    # Le perimetre du comparatif (#33777) : meme cle exclue des deux cotes.
    assert decision.EXCLUDED_JOB_KEYS == EXCLUDED_JOB_KEYS
    # La population de reference (#35030) : meme pool des deux cotes.
    assert decision.POOL_RULE == POOL_RULE


def test_les_scenarios_d_equivalence_sont_compares_sans_ecart():
    """Chaque scenario donne le meme signal des deux cotes."""
    compares = 0
    for nom, corps, runs, now in (_scenarios()
                                  + _scenarios_avec_log_precedent()):
        _comparer(nom, corps, runs, now)
        compares += 1
    assert compares >= 14, compares


def test_le_temoin_couvre_les_scenarios_demandes():
    """Les scenarios demands par la revue sont tous compares."""
    noms = {nom for nom, _, _, _ in (_scenarios()
                                     + _scenarios_avec_log_precedent())}
    for attendu in ("log vide", "un seul passage", "seuil franchi",
                     "seuil non franchi", "entree perimee de plus de 24 h",
                     "log corrompu"):
        assert attendu in noms, f"le scenario {attendu!r} n'est pas compare"


def test_une_entree_corrompue_ne_fait_plus_planter_la_garde():
    """Le seul ecart : une entree illisible est ignoree au lieu de lever.

    L'ancien code levait (erreur de l'organe reseau, non attrapee) ; le
    module pur saute l'entree et poursuit. La mesure, elle, est identique.
    """
    corps = "```variance-guard-log\n" + json.dumps({
        "entries": [{"ts": "pas une date", "runners": {}}],
        "signaled": {},
    }) + "\n```"
    ancien_entries, _ = parse_log_body(corps)
    try:
        merge_log(ancien_entries, find_slow_instances([_fenetre("pool-1")]), NOW)
    except Exception:
        ancien_leve = True
    else:
        ancien_leve = False

    verdict = decision.decide([_fenetre("pool-1")],
                               _document_depuis_corps(corps), NOW, host_of)
    assert ancien_leve, "le calcul d'origine ne leve plus sur une entree illisible"
    assert verdict["log_entries"] == 1
    assert verdict["runs_measured"] == 1


if __name__ == "__main__":  # pragma: no cover
    import pytest

    sys.exit(pytest.main([__file__]))
