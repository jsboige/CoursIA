#!/usr/bin/env python3
"""La lecture **paginee** des jambes d'un run (#32169, revue du 2026-12-17).

L'endpoint « jobs d'un run » rend **100 jobs par page**. Une lecture sans
pagination s'arretait a la centieme : les jambes au-dela **disparaissaient**
de l'inventaire, et avec elles l'echec qu'elles portaient -- l'organe
repondait alors « aucun test en echec » sur un run rouge (revue du
coordinateur sur #32409, 2026-12-17 : « un seul echec en 101e position
disparait »).

Deux garanties ici :

* la pagination est **explicite** : les pages sont lues jusqu'a la derniere,
  et un echec place a la 101e position est lu comme les autres ;
* la troncature a la **borne** est **signalee** : au-dela de la borne de
  lecture, l'inventaire est declare tronque (`InventaireTronque`) plutot que
  rendu comme un inventaire complet -- un inventaire tronque ne prouve
  rien, ni dans un sens ni dans l'autre.

Ce module est **pur** : il recoit ses lectures (`lectures`, le module qui
parle a l'API -- le meme schema que `pr_gate_red_base.py`), il ne parle
jamais au reseau lui-meme. La dependance va dans un seul sens.
"""
from __future__ import annotations

try:
    import pr_gate_red_classify as _pur
except ImportError:  # pragma: no cover - repli quand le module est importe en paquet
    from scripts.ci import pr_gate_red_classify as _pur  # type: ignore[no-redef]

#: Le vocabulaire des conclusions et des lectures vient du module pur.
RED = _pur.RED
parse_failing_tests = _pur.parse_failing_tests
parse_gate_checks = _pur.parse_gate_checks
parse_dwell = _pur.parse_dwell
parse_job_id = _pur.parse_job_id
parse_run_id = _pur.parse_run_id
failing_steps = _pur.failing_steps

#: La page de l'API : 100 jobs au plus.
PER_PAGE = 100

#: La borne de lecture : au-dela, l'inventaire est **declare** tronque.
MAX_PAGES = 20


class InventaireTronque(RuntimeError):
    """L'inventaire des jambes n'a pas pu etre lu entierement.

    L'exception porte les jambes **lues** : l'organe peut les classer, mais
    il doit dire que l'inventaire est incomplet -- sinon il rendrait un
    inventaire partiel comme s'il etait complet.
    """

    def __init__(
        self,
        run_id: int,
        jobs: list[dict],
        lues: int,
        total: int | None,
        pages: int,
    ) -> None:
        super().__init__(
            f"run {run_id} : inventaire des jambes tronque a la borne -- "
            f"{lues} jambes lues sur {total if total is not None else '?'}, "
            f"{pages} pages"
        )
        self.run_id = run_id
        self.jobs = jobs
        self.lues = lues
        self.total = total
        self.pages = pages


def read_jobs_paged(
    fetch_page,
    run_id: int,
    per_page: int = PER_PAGE,
    max_pages: int = MAX_PAGES,
) -> list[dict]:
    """Toutes les pages de l'inventaire des jambes d'un run.

    ``fetch_page(run_id, page, per_page)`` rend le payload JSON d'une page
    (``{"total_count": ..., "jobs": [...]}``).

    La lecture s'arrete a la derniere page **lue**, et lve
    `InventaireTronque` des que l'inventaire n'a pas pu etre lu entierement
    : dans ce cas les jobs lus sont ports par l'exception, et l'appelant doit
    les declarer comme un inventaire **incomplet**.
    """
    jobs: list[dict] = []
    total: int | None = None
    page = 1
    while True:
        payload = fetch_page(run_id, page, per_page)
        if not isinstance(payload, dict):
            raise RuntimeError(
                f"run {run_id} : page {page} de jobs : reponse inattendue"
            )
        if total is None and isinstance(payload.get("total_count"), int):
            total = payload["total_count"]
        page_jobs = [
            job for job in (payload.get("jobs") or []) if isinstance(job, dict)
        ]
        jobs.extend(page_jobs)
        if total is not None and len(jobs) >= total:
            break  # l'API dit combien il y en a : l'inventaire est complet
        if len(page_jobs) < per_page:
            break  # page partielle : c'etait la derniere
        page += 1
        if page > max_pages:
            raise InventaireTronque(run_id, jobs, len(jobs), total, max_pages)
    if total is not None and len(jobs) < total:
        raise InventaireTronque(run_id, jobs, len(jobs), total, max_pages)
    return jobs


def read_run_jobs(lectures, run_id: int) -> list[dict]:
    """Jambes d'un run, lues **page par page**.

    L'endpoint « get a workflow run » ne rend **pas** la liste des jambes :
    il faut l'endpoint dedie aux jobs. Sans lui, la base parait muette.

    La lecture est paginee : au-dela de la centieme jambe, les pages
    suivantes sont lues aussi -- un echec place a la 101e position est un
    echec comme les autres.
    """
    def fetch_page(run_id: int, page: int, per_page: int) -> dict:
        payload = lectures._gh_json(
            [
                f"repos/{lectures.REPO}/actions/runs/{run_id}/jobs"
                f"?per_page={per_page}&page={page}"
            ]
        )
        if not isinstance(payload, dict):
            raise RuntimeError(
                f"run {run_id} : page {page} de jobs : reponse inattendue"
            )
        return payload

    return read_jobs_paged(fetch_page, run_id)


def collect_red_legs(
    reds: dict,
    read_job_log,
    read_job_payload,
) -> tuple[list[str], list[dict], dict]:
    """Les jambes rouges d'une PR, lues et decortiquees.

    `reds` : nom de la jambe -> check-run (le fold par nom de l'organe).
    `read_job_log(job_id)` : le journal du job, en texte.
    `read_job_payload(job_id)` : la charge utile du job -- elle porte ses
    `steps[]`, donc le nom du **pas** qui a echoue.

    Rend `(pr_tests, pr_jobs, pr_checks)` :

    * `pr_tests` : les identifiants de tests en echec, lus dans les journaux ;
    * `pr_jobs` : une ligne par jambe rouge (job, run, tests, checks, DWELL,
      et les pas rouges de la jambe) ;
    * `pr_checks` : les checks que le gate nomme, tous jambes confondues.

    Le pas rouge est lu **a part** du journal : un journal pytest ne dit
    pas dans quel pas l'echec a eu lieu, et la charge utile du job le dit
    (mesure du 2026-12-18 sur #32802 : le rouge des trois jambes « Scripts
    Tests (CPU) » etait porte par le pas « Recensement des lectures hors
    filtre (#31204) », invisible dans le journal).
    """
    pr_tests: list[str] = []
    pr_jobs: list[dict] = []
    pr_checks: dict[str, list[dict]] = {
        "failing": [],
        "timed_out": [],
        "unconcluded": [],
    }
    for name, leg in sorted(reds.items()):
        job_id = parse_job_id(leg.get("details_url") or "")
        run_id = parse_run_id(leg.get("details_url") or "")
        log = ""
        log_error = ""
        checks: dict[str, list[dict]] = {
            "failing": [],
            "timed_out": [],
            "unconcluded": [],
        }
        steps: list[dict] = []
        if job_id:
            try:
                log = read_job_log(job_id)
            except RuntimeError as exc:
                # Une lecture qui echoue ne se lit PAS comme « rien » : la
                # jambe est muette, pas verte (revue Hermes de #32384,
                # 2026-12-16 : l'organe rendait « aucun test ni check en echec
                # releve » sur une PR qui portait deux jambes rouges).
                log = ""
                log_error = str(exc)
            try:
                steps = failing_steps(read_job_payload(job_id))
            except RuntimeError as exc:
                # La charge utile illisible ne vaut pas « pas de pas rouge » :
                # elle est declaree, et le pas reste inconnu.
                log_error = (log_error + " ; " if log_error else "") + str(exc)
        else:
            log_error = "aucun identifiant de job dans l'URL du check-run"
        failing = parse_failing_tests(log)
        checks = parse_gate_checks(log)
        pr_tests.extend(failing)
        for key in pr_checks:
            pr_checks[key].extend(checks[key])
        dwell = parse_dwell(log)
        pr_jobs.append(
            {
                "name": name,
                "job_id": job_id,
                "run_id": run_id,
                "failing_tests": failing,
                "gate_checks": checks,
                "dwell": dwell,
                "steps": steps,
                "journal_illisible": bool(log_error),
                "raison_illisible": log_error,
                "url": leg.get("details_url") or "",
            }
        )
    return pr_tests, pr_jobs, pr_checks


def collect_cancelled_logs(annules: dict, read_job_log) -> list[dict]:
    """Les jambes **ANNULEES** d'une PR, avec leur journal.

    Une annulation n'est pas un echec de contenu ; ce qui la rend
    **explicable** est son journal -- le marqueur `STARVED` que le gate
    ecrit quand il s'annule lui-meme a la famine (mesure du 2026-12-18 sur
    #32562, run 50274126535).

    Le journal illisible ne vaut pas « annulee sans cause » : la ligne
    simply dit que le journal n'a pas pu etre lu.
    """
    out: list[dict] = []
    for name, leg in sorted(annules.items()):
        job_id = parse_job_id(leg.get("details_url") or "")
        log = ""
        illisible = False
        if job_id:
            try:
                log = read_job_log(job_id)
            except RuntimeError:
                log = ""
                illisible = True
        else:
            illisible = True
        out.append(
            {"name": name, "job_id": job_id, "log": log, "journal_illisible": illisible}
        )
    return out


def run_evidence(
    lectures,
    run_id: int,
    max_jobs: int = 6,
    errors: list[str] | None = None,
) -> tuple[set[str], bool, dict]:
    """Preuves d'un run : (tests en echec, le run a-t-il rendu un verdict, checks du gate).

    Les trois lectures partagent **un seul** passage de journaux : un shard de
    200 Ko n'est pas lu deux fois pour la meme question.

    ``errors`` recoit, si on le fournit, la raison pour laquelle un journal
    n'a pas pu etre lu : la base dit alors « je n'ai pas pu lire », jamais
    « il n'y avait rien » (la branche PR doit dire la meme chose -- mesurage
    du 2026-12-16 sur la revue Hermes de #32384).

    Un inventaire **tronque** (au-dela de la borne de lecture) ne rend aucun
    verdict : les jambes non lues peuvent porter l'echec, donc le silence du
    run ne prouve rien. La troncature est portee par `errors`.

    Le **budget de jobs rouges** (`max_jobs`) a le meme contrat : la borne
    reste, mais ce qu'elle laisse dehors est **declare**. Un run qui porte
    plus de `max_jobs` job(s) rouge(s) voit ses journaux au-dela de la borne
    non lus : leur silence ne vaut pas absence d'echec, et le verdict rendu
    ne les couvre pas. La declaration est portee par `errors` -- c'est elle
    qui fait passer le classement de « candidat » a « inconnu » (revue du
    coordinateur sur #32409, 2026-12-17 : « sept jobs rouges sur la base,
    six journaux lisibles sans le test T, septieme portant T, puis T sur la
    PR » -- le test etait classe candidat sur une absence non etablie).
    """
    tronque: InventaireTronque | None = None
    try:
        jobs = list(lectures.read_run_jobs(run_id))
    except InventaireTronque as exc:
        jobs, tronque = list(exc.jobs), exc
    verdict = bool(jobs) and tronque is None
    if tronque is not None and errors is not None:
        errors.append(f"inventaire des jambes tronque : {tronque}")
    tests: set[str] = set()
    checks: dict[str, list[dict]] = {"failing": [], "timed_out": [], "unconcluded": []}
    rouges = [job for job in jobs if (job.get("conclusion") or "") in RED]
    hors_budget = len(rouges) - max_jobs
    if hors_budget > 0:
        message = (
            f"budget de jobs rouges atteint : {len(rouges)} jobs rouges, "
            f"{max_jobs} lus, {hors_budget} hors budget -- le silence des jobs "
            "non lus ne vaut pas absence d'echec"
        )
        if errors is not None:
            errors.append(message)
        else:
            # Sans canal d'erreur, la lecture reste declaree incomplete : le
            # verdict rendu ne couvre pas les jobs non lus.
            verdict = False
    for job in rouges[:max_jobs]:
        job_id = job.get("id")
        if not job_id:
            continue
        try:
            log = lectures.read_job_log(int(job_id))
        except RuntimeError as exc:
            verdict = False
            if errors is not None:
                errors.append(f"job {job_id} : {exc}")
            break
        tests.update(parse_failing_tests(log))
        parsed = parse_gate_checks(log)
        for key in checks:
            checks[key].extend(parsed[key])
    return tests, verdict, checks
