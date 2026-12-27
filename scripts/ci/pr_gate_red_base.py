#!/usr/bin/env python3
"""Le choix de la base : quel run de la branche de base sert de reference.

Ce module porte la **selection** de la base -- les candidats, leur ordre,
et les exclusions -- pour l'organe `scripts/ci/classify_pr_gate_red.py`
(mode PR) et son module de mode run (`scripts/ci/pr_gate_red_run.py`).

Il est separe de l'organe pour une raison mesuree : reunis, les deux
depassaient le plafond des scripts neufs (800 lignes,
`scripts/tests/test_script_size_ratchet.py`) -- le meme motif que la
scission du mode run.

Comme le mode run, il **recoit** ses lectures : il n'appelle jamais `gh`
lui-meme, il demande au module qu'on lui passe (`lectures`) le flux JSON de
l'API et les preuves d'un run. La dependance va dans un seul sens, et le
module se teste sans reseau.
"""
from __future__ import annotations

try:
    import pr_gate_red_classify as _pur
except ImportError:  # pragma: no cover - repli quand le module est importe en paquet
    from scripts.ci import pr_gate_red_classify as _pur  # type: ignore[no-redef]

#: Le vocabulaire des conclusions vient du module pur, jamais d'une copie.
RED = _pur.RED
GREEN = _pur.GREEN

#: Nombre de candidats essaies avant d'abandonner. Le choix est recent
#: d'abord : un run plus ancien mais lisible ne doit pas pouvoir sortir du
#: balayage par le seul fait que l'API l'a rendu plus tard.
MAX_BASE_RUNS = 4


def base_reason(read_errors: list[str], verdict: bool | None = None) -> str:
    """La raison pour laquelle la base ne dit rien.

    Une base muette doit dire **pourquoi** elle est muette : « je n'ai pas
    pu lire » n'est jamais « il n'y avait rien ».

    ``verdict`` distingue les deux silences : une base **sans** verdict (rien
    de lisible) et une base **avec** verdict mais une lecture candidate
    perdue. Dans le second cas, le verdict ne couvre pas la lecture perdue :
    le dire evite de lire le silence de la base comme une absence d'echec
    (revue du coordinateur sur #32409, 2026-12-17).
    """
    if read_errors:
        if verdict:
            return (
                "verdict de base rendu, mais une lecture candidate a echoue "
                "-- son silence ne vaut pas absence d'echec : "
                + " ; ".join(read_errors)
            )
        return "aucun journal de la base lisible : " + " ; ".join(read_errors)
    return "aucun verdict exploitable dans les runs candidats"


def base_runs_for(
    lectures,
    workflow_path: str,
    base_branch: str,
    before: str | None = None,
    exclude_run_id: int | None = None,
    exclude_head_sha: str | None = None,
) -> list[int]:
    """Runs candidats du workflow donne sur la branche de base, par ordre de preference.

    On privilegie les runs **rouges** conclus (ceux qui portent un echec de
    contenu a comparer), puis les verts (un run vert rend un verdict : rien
    n'y echoue, c'est une base exploitable). Un run en cours n'a pas de
    verdict, un run `cancelled` non plus -- le gate lui-meme le dit : une
    annulation n'est pas un echec.

    La liste est **ordonnee** -- les rouges d'abord, et dans chaque groupe
    le plus recent d'abord -- et l'analyse la parcourt jusqu'a trouver un
    run lisible : un run ancien peut avoir perdu ses jobs (mesure du
    2026-12-16 : le run `48505715726`, du 2026-12-10, ne rend **aucune**
    jambe -- l'API ne sert plus ses enregistrements), et s'arreter sur lui
    ferait dire « base absente » alors qu'un run plus recent, lui, est
    lisible.

    Chaque groupe est **borne** a MAX_BASE_RUNS : sans cette borne par
    groupe, les rouges -- quand ils sont tous morts -- etouffent les verts,
    les seuls lisibles (mesure du 2026-12-17, `perimeter-review-guard.yml`
    sur `main` : 52 rouges morts pour 15 verts, dont celui du 15/12 se lit ;
    le balayage s'arretait au quatrieme candidat et rendait « base absente »
    sur une base parfaitement lisible).

    ``before`` (horodatage ISO du run analyse) ne garde que les runs
    **anterieurs** : c'est ce qu'exige le mode « run », dont la base est
    l'etat d'avant le run analyse, et non l'etat d'apres.

    ``exclude_run_id`` et ``exclude_head_sha`` retirent le run **analyse**
    lui-meme et les runs de la **meme tete** : une base ne peut pas etre le
    run qu'on analyse (revue NanoClaw de #32409, P2-3). Sans cette
    exclusion, le repli « posterieur » du mode run retenait le run analyse
    comme base, et le verdict s'annonçait « herite de la base » sans
    qu'aucune comparaison n'ait eu lieu.
    """
    payload = lectures._gh_json(
        [
            f"repos/{lectures.REPO}/actions/workflows/{workflow_path}/runs"
            f"?branch={base_branch}&per_page=100"
        ]
    )
    if not isinstance(payload, dict):
        return []
    runs = payload.get("workflow_runs") or []
    reds: list[tuple[int, str]] = []
    greens: list[tuple[int, str]] = []
    for run in runs:
        if not isinstance(run, dict):
            continue
        if run.get("status") != "completed":
            continue
        run_id = int(run["id"])
        created_at = str(run.get("created_at") or "")
        if before and not created_at < before:
            continue
        if exclude_run_id is not None and run_id == exclude_run_id:
            continue
        if exclude_head_sha and str(run.get("head_sha") or "") == exclude_head_sha:
            continue
        if run.get("conclusion") in RED:
            reds.append((run_id, created_at))
        elif run.get("conclusion") in GREEN:
            greens.append((run_id, created_at))
    # Ordre **explicite** : le plus recent d'abord, dans chaque groupe.
    # L'API rend les runs du plus recent au plus ancien, mais s'y fier
    # rendrait l'ordre dependant de l'API -- et le balayage s'arrete au
    # quatrieme candidat : un run plus ancien mais lisible ne serait jamais
    # essaye (revue NanoClaw de #32409, P3).
    reds.sort(key=lambda item: item[1], reverse=True)
    greens.sort(key=lambda item: item[1], reverse=True)
    # Les rouges les plus recents d'abord, **bornes** a MAX_BASE_RUNS, puis
    # les verts les plus recents, bornes eux aussi. La borne **par groupe**
    # est ce qui rend la base atteignable : sans elle, un workflow dont les
    # runs rouges sont morts (que l'API ne sert plus -- 0 jambe) etouffe les
    # verts, qui sont precisement les runs lisibles (mesure du 2026-12-17 :
    # sur `perimeter-review-guard.yml`, `main` portait 52 runs rouges et 15
    # verts ; les 52 rouges sont tous morts, le vert du 15/12 se lit).
    return (
        [run_id for run_id, _ in reds[:MAX_BASE_RUNS]]
        + [run_id for run_id, _ in greens[:MAX_BASE_RUNS]]
        + [run_id for run_id, _ in reds[MAX_BASE_RUNS:]]
        + [run_id for run_id, _ in greens[MAX_BASE_RUNS:]]
    )


def base_run_for(lectures, workflow_path: str, base_branch: str) -> int | None:
    """Premier run candidat du workflow sur la branche de base, ou None."""
    candidates = base_runs_for(lectures, workflow_path, base_branch)
    return candidates[0] if candidates else None


def pick_base_run(
    lectures,
    workflow: str,
    base_branch: str,
    before: str | None = None,
    errors: list[str] | None = None,
    exclude_run_id: int | None = None,
    exclude_head_sha: str | None = None,
) -> tuple[tuple[set[str], bool, dict] | None, int | None, list[int]]:
    """Choisit le run de base **lisible** : (preuves, run retenu, candidats essayes).

    On parcourt les candidats jusqu'a trouver un run lisible : un run ancien
    peut avoir perdu ses jobs, et s'arreter sur lui ferait dire « base
    absente » alors qu'un run plus recent est lisible.

    ``before`` ne garde que les runs anterieurs a l'horodatage donne : c'est
    l'exigence du mode « run », dont la base est l'etat d'avant le run
    analyse.

    ``errors`` recoit la raison pour laquelle un journal de la base n'a pas pu
    etre lu : la base dit alors « je n'ai pas pu lire », jamais « il n'y avait
    rien ».

    ``exclude_run_id`` et ``exclude_head_sha`` sont transmis a
    ``base_runs_for`` : le run analyse et les runs de sa tete ne peuvent pas
    etre sa propre base.
    """
    candidates = lectures.base_runs_for(
        workflow,
        base_branch,
        before=before,
        exclude_run_id=exclude_run_id,
        exclude_head_sha=exclude_head_sha,
    )
    tried: list[int] = []
    # La fenetre de recherche couvre **les deux groupes** : la liste rendue
    # par `base_runs_for` place les rouges les plus recents, puis les verts
    # les plus recents, chacun borne a MAX_BASE_RUNS. Un balayage arrete au
    # quatrieme candidat ne verrait que des rouges -- morts -- et rendrait
    # « base absente » la ou un vert lisible permet de trancher.
    for candidate in candidates[:2 * MAX_BASE_RUNS]:
        tried.append(candidate)
        tests, verdict, checks = lectures.run_evidence(candidate, errors=errors)
        if verdict or tests or checks["failing"] or checks["timed_out"]:
            return (tests, verdict, checks), candidate, tried
    return None, None, tried
