#!/usr/bin/env python3
"""Recense les runs du `PR gate` et nomme la cause de chaque conclusion.

Pourquoi cet organe existe
---------------------------
Mesure du 2026-12-20 (fenetre de 20 runs de `.github/workflows/pr-gate.yml`) :
**17 runs termines, 0 succes** (10 `failure` + 7 `cancelled`), sur 14 branches
distinctes et 8+ lanes. Le journal du job est **inaccessible** :
`GET .../actions/jobs/<id>/logs` rend `BlobNotFound` sur les runners
self-hosted (le blob disparait quand le runner est recycle) -- le verdict du
gate est donc illisible par le canal habituel.

Le verdict reste lisible **ailleurs** : la job porte son `check_run_url`, et
ce check-run porte `output.summary`, que le script publie
(`scripts/pr_gate.py` : `write_step_summary` et le check-run de la job).
Cet organe lit **cette** surface, jamais le log.

Le piege mesure (le meme jour) : la surface `GET /commits/<sha>/check-runs`
**ne fait pas fiable** -- le check-run d'un evenement `pull_request` est
attache au SHA de fusion, pas a celui de la tete. Sur 8 runs de la fenetre,
la liste des check-runs de la tete ne portait **aucun** `PR gate` alors que
le verdict etait la, complet, sur le check-run de la job. L'absence de
verdict se lit donc sur la **job** (`/actions/runs/<id>/jobs` ->
`check_run_url`), jamais sur la tete.

Classes (la classe dit ce qui MANQUE ou ce qui BLOQUE, pas « rouge ») :

``vert``
    le run a reussi.
``starve``
    le verdict dit `STARVED` : tous les constituants sont en file, aucun
    runner ne les prend -- la famine du parc, pas un echec de contenu.
``runner_perdu``
    le gate nomme un constituant **mort en cours de route** (`runner lost
    mid-step`) : le code n'a jamais ete mesure. Le remede est de rejouer le
    run de l'ENFANT, pas celui du gate.
``dwell``
    le gate est en plancher DWELL : verdict differe, pas un echec.
``defaut_du_gate``
    le gate n'a pas trouve sa propre ligne de verdict dans son log
    (`aucune ligne de verdict [pr-gate] ...`) : c'est un defaut du gate
    lui-meme (#15825), pas le contenu de la PR.
``rouge_nomme``
    le verdict existe et nomme les constituants rouges : le contenu est en
    cause.
``verdict_absent``
    la job a conclu, mais son check-run ne porte **aucun** resume : la job
    est morte avant l'agregateur (checkout, setup-python, install). La PR est
    bloquee sans que rien ne dise pourquoi.
``job_absent``
    le run n'a **aucune** job `PR gate` : elle n'a jamais demarre.

Sortie
------
Table (une ligne par run) ou JSON (`--json`). Les codes de sortie suivent la
convention du depot : ``0`` = mesure faite, ``2`` = lecture impossible
(reseau, jeton, permission).

Usage
-----
    python scripts/ci/pr_gate_census.py --limit 20
    python scripts/ci/pr_gate_census.py --limit 40 --json > census.json
"""

from __future__ import annotations

import argparse
import json
import os
import sys
import urllib.error
import urllib.request
from typing import Any, Callable

REPO = "jsboige/CoursIA"
WORKFLOW = "pr-gate.yml"
GATE_JOB = "PR gate"

VERT = "vert"
STARVE = "starve"
RUNNER_PERDU = "runner_perdu"
DWELL = "dwell"
DEFAUT_GATE = "defaut_du_gate"
ROUGE_NOMME = "rouge_nomme"
VERDICT_ABSENT = "verdict_absent"
JOB_ABSENT = "job_absent"

#: Les classes qui disent « la PR est bloquee sans que rien ne l'explique ».
CLASSES_VERDICT_MUET = (VERDICT_ABSENT, JOB_ABSENT)

Fetch = Callable[[str], dict]


def _token() -> str:
    """Jeton de lecture : env d'abord, puis la resolution d'identite du depot.

    L'organe est en lecture seule ; il ne ecrit jamais sur GitHub.
    """
    for nom in ("GH_TOKEN", "GITHUB_TOKEN"):
        valeur = os.environ.get(nom)
        if valeur:
            return valeur.strip()
    racine = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
    if racine not in sys.path:
        sys.path.insert(0, racine)
    try:
        import gh_identity  # type: ignore[import-not-found]

        jeton = gh_identity.resolve_gh_token()
    except Exception:  # pragma: no cover - depend de la machine
        jeton = ""
    return (jeton or "").strip()


def _http_fetch(token: str) -> Fetch:
    def _fetch(url: str) -> dict:
        requete = urllib.request.Request(
            url,
            headers={
                "Authorization": f"Bearer {token}",
                "Accept": "application/vnd.github+json",
                "X-GitHub-Api-Version": "2022-11-28",
            },
        )
        with urllib.request.urlopen(requete, timeout=30) as reponse:
            return json.loads(reponse.read().decode("utf-8"))

    return _fetch


def classer(conclusion: str | None, resume: str | None, job_presente: bool = True) -> str:
    """Classe une conclusion de gate. Fonction pure : testable sans reseau.

    ``job_presente`` dit si la job `PR gate` existe pour le run analyse.
    """
    if not job_presente:
        return JOB_ABSENT
    if conclusion == "success":
        return VERT
    texte = (resume or "").strip()
    if not texte:
        return VERDICT_ABSENT
    if texte.startswith("STARVED"):
        return STARVE
    if "aucune ligne de verdict" in texte:
        return DEFAUT_GATE
    if "runner lost mid-step" in texte:
        return RUNNER_PERDU
    if texte.startswith("DWELL"):
        return DWELL
    return ROUGE_NOMME


def _verdict_de_la_job(
    fetch: Fetch, run_id: Any, repo: str = REPO
) -> tuple[bool, str | None, str | None]:
    """Retourne (job_presente, resume, conclusion) de la job `PR gate`.

    Source autoritee : `check_run_url` de la job. La liste des check-runs de
    la tete n'est PAS fiable (le check-run d'un `pull_request` est attache
    au SHA de fusion) -- mesure du 2026-12-20.
    """
    jobs = fetch(
        f"https://api.github.com/repos/{repo}/actions/runs/{run_id}/jobs?per_page=100"
    ).get("jobs", [])
    for job in jobs:
        if (job.get("name") or "").strip().lower() != GATE_JOB.lower():
            continue
        url = job.get("check_run_url")
        if not url:
            return True, None, job.get("conclusion")
        check = fetch(url)
        sortie = check.get("output") or {}
        return True, sortie.get("summary"), check.get("conclusion")
    return False, None, None


def recenser(
    fetch: Fetch,
    repo: str = REPO,
    workflow: str = WORKFLOW,
    limit: int = 20,
) -> list[dict[str, Any]]:
    """Recense les runs **termines** du workflow et classe chacun.

    Les runs encore en cours sont ignores : un verdict n'existe pas encore.
    """
    api = f"https://api.github.com/repos/{repo}"
    brut = fetch(
        f"{api}/actions/workflows/{workflow}/runs?per_page={max(1, min(limit, 100))}"
    )
    lignes: list[dict[str, Any]] = []
    for run in brut.get("workflow_runs", []):
        if run.get("status") != "completed":
            continue
        job_presente, resume, conclusion = _verdict_de_la_job(fetch, run.get("id"), repo)
        lignes.append(
            {
                "run_id": run.get("id"),
                "branche": run.get("head_branch"),
                "conclusion": run.get("conclusion"),
                "classe": classer(conclusion or run.get("conclusion"), resume, job_presente),
                "verdict": (resume or "")[:400],
                "sha": run.get("head_sha"),
            }
        )
    return lignes


def _compter(lignes: list[dict[str, Any]]) -> dict[str, int]:
    effectifs: dict[str, int] = {}
    for ligne in lignes:
        effectifs[ligne["classe"]] = effectifs.get(ligne["classe"], 0) + 1
    return effectifs


def _rendre(lignes: list[dict[str, Any]]) -> str:
    if not lignes:
        return "aucun run termine dans la fenetre"
    sortie = []
    for ligne in lignes:
        verdict = (ligne["verdict"] or "").replace("\n", " ")
        if len(verdict) > 120:
            verdict = verdict[:117] + "..."
        sortie.append(
            f"{ligne['run_id']}  {ligne['classe']:<20} {ligne['conclusion']:<10} "
            f"{ligne['branche']}"
        )
        if verdict:
            sortie.append(f"    {verdict}")
    effectifs = _compter(lignes)
    sortie.append("")
    sortie.append("effectifs : " + ", ".join(f"{k}={v}" for k, v in sorted(effectifs.items())))
    muets = sum(v for k, v in effectifs.items() if k in CLASSES_VERDICT_MUET)
    sortie.append(f"verdicts muets : {muets}/{len(lignes)}")
    return "\n".join(sortie)


def main(argv: list[str] | None = None) -> int:
    analyseur = argparse.ArgumentParser(description=__doc__)
    analyseur.add_argument("--repo", default=REPO)
    analyseur.add_argument("--workflow", default=WORKFLOW)
    analyseur.add_argument("--limit", type=int, default=20)
    analyseur.add_argument("--json", action="store_true")
    args = analyseur.parse_args(argv)

    jeton = _token()
    if not jeton:
        print("Jeton GitHub introuvable (GH_TOKEN / GITHUB_TOKEN) -- mesure impossible.", file=sys.stderr)
        return 2
    try:
        lignes = recenser(
            _http_fetch(jeton), repo=args.repo, workflow=args.workflow, limit=args.limit
        )
    except urllib.error.HTTPError as exc:
        print(f"API GitHub : HTTP {exc.code} -- mesure impossible.", file=sys.stderr)
        return 2
    except urllib.error.URLError as exc:
        print(f"API GitHub injoignable : {exc.reason} -- mesure impossible.", file=sys.stderr)
        return 2

    if args.json:
        print(json.dumps({"lignes": lignes, "effectifs": _compter(lignes)}, indent=2, ensure_ascii=False))
    else:
        print(_rendre(lignes))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
