#!/usr/bin/env python3
"""Garde advisory de variance des runners self-hosted (#15574 item 4).

POURQUOI CE SCRIPT EXISTE
-------------------------
Un meme test CPU rend 342 s sur deux runners et ne termine meme pas en trois
fois ce temps sur deux autres, a code constant (#15574, contre-experience
5ef6d259 du 2026-09-11). Un timeout qui tue un job lent fait alors rougir la
PR d'un tiers pour une raison qui ne vient pas de son diff.

L'item 4, arbitre par ai-01 (c.5916600342) : un runner est SIGNALE quand un
meme job y depasse 3x la mediane du pool pour ce job, au moins 2 fois sur
24 h. La garde est ADVISORY : elle ouvre une issue qui nomme le runner et
son hote, et n'eteint rien -- le retrait reste au proprietaire de l'hote.

POURQUOI UNE BRANCHE DE DONNEES ET PAS UNE ISSUE DE SUIVI
--------------------------------------------------------
Le log glissant (les instances lentes, avec l'OCCURRENCE de chacune -- le
run, sa fenetre de debut/fin -- sur 24 h) vit dans
la BRANCHE DE DONNEES `data/runner-variance-guard`, fichier
`runner-variance-log.json`. Il y vivait dans le corps d'une issue de suivi,
relue, enrichie et raza-24 h a chaque passage : une issue de suivi ne peut
jamais etre fermee sans perdre l'etat du garde, et elle encombre l'urne
(#31033). Une branche et un fichier versionne sont durables, lisibles par un
humain (`git show data/runner-variance-guard:runner-variance-log.json`) et
insensibles a la fermeture d'une issue ; un artefact de workflow expire et
un cache ne dure pas.

L'OCCURRENCE est ce qui rend la preuve relisible a la source (#34131) :
avant, chaque instance lente etait estampillee a l'heure du PASSAGE DE
MESURE, si bien que deux occurrences distinctes s'affichaient au meme
horodatage, sans identifiant de run -- ni localisables dans l'UI Actions, ni
distinguables l'une de l'autre. L'heure de la mesure est desormais reprise
a part, explicitement etiquettee.

Le jeton de workflow plafonne a 1000 requetes/h et par depot, et le depot
tourne a ~780 runs/h mesures (cf runner-coresidence-advisory.yml) : une
fenetre 24 h en un run = ~19 000 appels jobs, quintuple le plafond. Chaque
run de la garde mesure donc une fenetre D'UNE HEURE (le maximum qui tient
sous le plafond, meme discipline que l'organe de co-residence), et le
criterium « 2 fois sur 24 h sur un MEME JOB » se joue sur un LOG ACCUMULE.

OU EST LA DECISION
------------------
Le calcul (fusion du log, seuil, forme du signal) vit dans le module PUR
`scripts/ci/runner_variance_decision.py` : il ne parle ni au reseau, ni au
disque, ni a l'horloge. Ce script collecte la fenetre mesuree (reseau),
lit le log (disque), appelle `decide()` et rend le verdict. La garde
n'ouvre une issue QUE sur signal, et ne cherche aucune issue par titre.

Le signal ne declenche AUCUN exit non nul : la garde est advisory par
construction (schedule + workflow_dispatch, jamais pull_request/push), et
c'est le workflow qui ouvre l'issue quand le verdict JSON en porte une.

Sorties : exit 0 = mesure rendue (signal ou non) ; exit 2 = instrument casse
(erreur de collecte, cf fail-loud de measure_runner_demand.py, jamais un
zero propre qui se lirait « aucun runner lent »).
"""

from __future__ import annotations

import argparse
import json
import sys
from datetime import datetime, timedelta, timezone
from pathlib import Path

# Reutilisation de la collecte de l'organe de mesure (#15574 items 1-2) :
# meme pagination, memes garde-fous fail-loud, meme extraction d'hote.
sys.path.insert(0, str(Path(__file__).resolve().parent))
from measure_runner_demand import (  # noqa: E402
    MeasurementError,
    RateLimitError,
    _minimal_run,
    collect_jobs,
    collect_runs,
    host_of,
    parse_time,
)
from runner_variance_decision import (  # noqa: E402
    DEFAULT_MEDIAN_FLOOR_MINUTES,
    DEFAULT_MIN_HITS,
    DEFAULT_MIN_POOL,
    DEFAULT_THRESHOLD,
    decide,
)

DEFAULT_REPO = "jsboige/CoursIA"
DEFAULT_WINDOW_MINUTES = 60.0


def collect_window(
    repo: str,
    until: datetime,
    window_minutes: float,
) -> list[dict]:
    since = until - timedelta(minutes=window_minutes)
    runs = collect_runs(repo, since, until)
    minimal = []
    for row in runs:
        jobs = collect_jobs(repo, int(row["id"]))
        minimal.append(_minimal_run(row, jobs))
    return minimal


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--repo", default=DEFAULT_REPO)
    parser.add_argument("--window-minutes", type=float, default=DEFAULT_WINDOW_MINUTES)
    parser.add_argument("--threshold", type=float, default=DEFAULT_THRESHOLD)
    parser.add_argument("--min-hits", type=int, default=DEFAULT_MIN_HITS)
    parser.add_argument("--min-pool", type=int, default=DEFAULT_MIN_POOL)
    parser.add_argument("--median-floor-minutes", type=float, default=DEFAULT_MEDIAN_FLOOR_MINUTES)
    parser.add_argument("--log-file", type=Path, default=None,
                        help="log glissant lu sur la branche de donnees (JSON)")
    parser.add_argument("--now", default=None, help="horodatage ISO (tests/rejeux)")
    parser.add_argument("--json", action="store_true")
    args = parser.parse_args(argv)

    now = parse_time(args.now) if args.now else datetime.now(timezone.utc)
    try:
        runs = collect_window(args.repo, now, args.window_minutes)
    except RateLimitError as exc:
        # Quota d'installation cote plateforme : l'instrument est sain et le
        # passage suivant mesurera. Verdict degrade (measured=false) et exit 0 :
        # une famine de quota ne doit ni rougir la garde ni toucher le log
        # glissant (#18763 : 2 des 3 echecs mesures).
        degraded = {
            "measured": False,
            "reason": "installation rate limit",
            "detail": str(exc),
            "window_minutes": args.window_minutes,
            "advisory": True,
        }
        if args.json:
            print(json.dumps(degraded, ensure_ascii=False, indent=1))
        else:
            print(f"MESURE_IMPOSSIBLE (installation rate limit): {exc}")
        return 0
    except MeasurementError as exc:
        print(f"BROKEN INSTRUMENT: {exc}", file=sys.stderr)
        return 2

    prior_log = (args.log_file.read_text(encoding="utf-8")
                 if args.log_file and args.log_file.is_file() else "")
    verdict = {
        "window_minutes": args.window_minutes,
        **decide(
            runs,
            prior_log,
            now,
            host_of,
            threshold=args.threshold,
            min_pool=args.min_pool,
            median_floor_minutes=args.median_floor_minutes,
            min_hits=args.min_hits,
            repo=args.repo,
        ),
    }

    if args.json:
        print(json.dumps(verdict, ensure_ascii=False, indent=1))
    else:
        print(f"runs mesures: {verdict['runs_measured']} | runners lents (fenetre): "
              f"{len(verdict['window_slow_runners'])} | signaux "
              f"(>= {args.min_hits} hits sur un meme job/24 h): "
              f"{len(verdict['all_signals'])} "
              f"dont nouveaux: {len(verdict['signals'])}")
        for signal in verdict["signals"]:
            print(f"  SIGNAL {signal['runner']} (hote {signal['host']}) : "
                  f"{signal['hit_count']} instances lentes sur un meme job")
    return 0


if __name__ == "__main__":
    sys.exit(main())
