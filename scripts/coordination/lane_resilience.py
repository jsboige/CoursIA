#!/usr/bin/env python3
"""Mesure de la resilience d'une lane : une ligne horaire et un seuil d'alerte (#28115).

Le principe de #28115 : **aucune panne d'un role ou d'un organe ne doit
arreter la production des lanes**, et une chute doit etre visible **en une
heure**, pas decouverte par le mainteneur en fin de journee. L'incident du
22/11 est la mesure de reference : 8 a 12 PRs ouvertes par heure le matin,
2 a 4 l'apres-midi ; 11 fusions entre 16:43Z et 20:40Z, sous le plancher de
20 par 4 h.

Ce que mesure cet organe, et rien d'autre :

  * une **ligne horaire par lane** : PRs ouvertes et PRs fusionnees, par heure
    UTC ;
  * la **file de grains** : le nombre de claims ouverts de la lane ;
  * un **seuil d'alerte** : sur les deux dernieres heures, une serie en
    dessous de la MOITIE de sa moyenne sur les 24 heures precedentes est
    signalee.

L'etat d'une lane est lu la ou il fait foi : le tag `Grain:` du corps des PRs
(il porte la lane) et les commentaires `[CLAIMED]` des issues. Rien n'est
devine, rien n'est demande a un humain.

Usage :

    python scripts/coordination/lane_resilience.py --lane myia-ai-01:CoursIA-2
    python scripts/coordination/lane_resilience.py --lane myia-ai-01:CoursIA-2 --json
    python scripts/coordination/lane_resilience.py --lane myia-ai-01:CoursIA-2 --alerte-seule

Codes de sortie : 0 (rien a signaler) · 2 (un seuil est franchi) · 1 (la
mesure n'a pas pu etre faite : l'organe ne forge aucun verdict).
"""

from __future__ import annotations

import argparse
import json
import re
import subprocess
import sys
from datetime import datetime, timedelta, timezone
from typing import Callable, Iterable, Sequence

#: Le depot mesure.
REPO = "jsboige/CoursIA"

#: Le tag de grain -- premiere ligne du body d'une PR ou d'un issue ; il porte
#: la lane (`Grain: <TIER>/<GENRE> -- lane <machine:workspace> -- prev: ...`).
GRAIN_RE = re.compile(r"^[ \t]*Grain:[ \t]*(?P<rest>.*)$", re.MULTILINE)
LANE_RE = re.compile(r"\blane[ \t]+(?P<lane>[A-Za-z0-9_.\-]+:[A-Za-z0-9_.\-]+)")

#: Les marqueurs d'une claim de grain sur une issue.
CLAIM_RE = re.compile(r"\[CLAIMED(?:-AMEND)?\]", re.IGNORECASE)


def attribuer_lane(body: str | None) -> str | None:
    """La lane d'un corps de PR ou d'issue, lue dans son tag `Grain:`.

    Le tag est l'autorite : un corps qui MENTIONNE une autre lane (un
    renvoi, un exemple) ne attribue rien. Sans tag, rien n'est attribue.
    """
    if not body:
        return None
    for ligne in GRAIN_RE.findall(body):
        found = LANE_RE.search(ligne)
        if found:
            return found.group("lane")
    return None


def _heure(stamp: str | None) -> str | None:
    """L'heure UTC d'un timestamp ISO, a l'heure près."""
    if not stamp:
        return None
    try:
        moment = datetime.fromisoformat(stamp.replace("Z", "+00:00"))
    except ValueError:
        return None
    if moment.tzinfo is None:
        moment = moment.replace(tzinfo=timezone.utc)
    return moment.astimezone(timezone.utc).strftime("%Y-%m-%dT%H")


def _replier_heures(
    evenements: Iterable[tuple[str, str]], maintenant: datetime, heures: int
) -> dict[str, dict[str, int]]:
    """Replie des evenements (cle, heure) sur une fenetre d'heures.

    Rend, pour chaque heure de la fenetre (la plus recente en dernier), le
    compte des evenements de chaque cle. Une heure sans evenement est
    presente avec un compte nul : une serie horaire qui n'a pas de trous
    distingue « rien ne s'est passe » de « on ne sait pas ».
    """
    debut = maintenant.replace(minute=0, second=0, microsecond=0) - timedelta(
        hours=heures - 1
    )
    bornes = [debut + timedelta(hours=i) for i in range(heures)]
    series = {
        moment.strftime("%Y-%m-%dT%H"): {"ouvertes": 0, "fusionnees": 0, "claims": 0}
        for moment in bornes
    }
    for cle, heure in evenements:
        if heure in series:
            series[heure][cle] = series[heure].get(cle, 0) + 1
    return series


def moyenne_serie(
    series: dict[str, dict[str, int]],
    cle: str,
    maintenant: datetime,
    heures_reference: int = 24,
    exclure_heures: int = 0,
) -> float:
    """La moyenne horaire d'une serie sur une fenetre de reference.

    La fenetre se termine a `maintenant` et RECULE de `exclure_heures` : la
    reference exclut ainsi les heures surveillees -- on compare la situation
    actuelle a une moyenne qui ne la contient pas.
    """
    fin = maintenant.replace(minute=0, second=0, microsecond=0) - timedelta(
        hours=exclure_heures
    )
    bornes = [
        (fin - timedelta(hours=heures_reference - 1 - i)).strftime("%Y-%m-%dT%H")
        for i in range(heures_reference)
    ]
    total = 0
    compte = 0
    for heure in bornes:
        ligne = series.get(heure)
        if ligne is None:
            continue
        total += int(ligne.get(cle, 0))
        compte += 1
    if not compte:
        return 0.0
    return total / compte


def surveiller(
    series: dict[str, dict[str, int]],
    cle: str,
    maintenant: datetime,
    *,
    seuil: float = 0.5,
    heures_surveillees: int = 2,
    heures_reference: int = 24,
) -> dict[str, object]:
    """Verdict de surveillance d'une serie.

    Rend ``serie``, ``moyenne_reference`` (le rythme horaire de reference),
    ``recent`` (le compte sur les dernieres heures surveillees),
    ``recent_par_heure``, ``seuil_franchi`` et ``raison``.

    La comparaison se fait **entre des rythmes** : le rythme horaire des
    heures surveillees contre le seuil applique au rythme horaire de
    reference -- un total et une moyenne ne sont pas comparables.
    """
    debut_surveille = maintenant.replace(minute=0, second=0, microsecond=0) - timedelta(
        hours=heures_surveillees - 1
    )
    surveillees = [
        (debut_surveille + timedelta(hours=i)).strftime("%Y-%m-%dT%H")
        for i in range(heures_surveillees)
    ]
    recent = sum(int(series.get(heure, {}).get(cle, 0)) for heure in surveillees)
    recent_par_heure = recent / heures_surveillees if heures_surveillees else 0.0
    reference = moyenne_serie(
        series,
        cle,
        maintenant,
        heures_reference=heures_reference,
        exclure_heures=heures_surveillees,
    )
    franchi = reference > 0 and recent_par_heure < seuil * reference
    return {
        "serie": cle,
        "moyenne_reference": round(reference, 3),
        "recent": recent,
        "recent_par_heure": round(recent_par_heure, 3),
        "heures_surveillees": heures_surveillees,
        "heures_reference": heures_reference,
        "seuil": seuil,
        "seuil_franchi": bool(franchi),
        "raison": (
            f"{recent_par_heure:.2f} / h sur {heures_surveillees} h, sous la moitie "
            f"de la moyenne ({reference:.2f} / h sur {heures_reference} h)"
            if franchi
            else ""
        ),
    }


def ligne_rapport(lane: str, verdicts: Sequence[dict[str, object]]) -> str:
    """La ligne horaire, prete a etre posee sur le dashboard de la lane."""
    parts = [f"lane {lane}"]
    for verdict in verdicts:
        marque = "ALERTE" if verdict.get("seuil_franchi") else "ok"
        parts.append(
            f"{verdict.get('serie')}={verdict.get('recent')}"
            f"/{verdict.get('heures_surveillees')}h"
            f" (moyenne {verdict.get('moyenne_reference')}/h sur "
            f"{verdict.get('heures_reference')}h) {marque}"
        )
    return " · ".join(parts)


# --- Lecture des faits ------------------------------------------------------
#: Le runner : `(commande, args) -> (code, stdout, stderr)`.
Runner = Callable[[Sequence[str], Sequence[str]], tuple[int, str, str]]


def _gh_json(
    requete: str, *, repo: str = REPO, runner: Runner | None = None
) -> dict:
    """La reponse d'une requete GraphQL de recherche (une page de 100)."""
    if runner is None:
        def runner(argv: Sequence[str], args: Sequence[str]) -> tuple[int, str, str]:
            proc = subprocess.run(
                [*argv, *args], capture_output=True, text=True, encoding="utf-8", errors="replace"
            )
            return proc.returncode, proc.stdout or "", proc.stderr or ""

    requete_chercher = (
        "query($q:String!){ search(query:$q, type:ISSUE, first:100){ nodes{ ... on PullRequest"
        " { number createdAt mergedAt body url } ... on Issue { number createdAt body url } } } }"
    )
    code, out, err = runner(
        ["gh", "api", "graphql", "-f", f"query={requete_chercher}", "-F", f"q={requete}"],
        [],
    )
    if code != 0:
        raise RuntimeError(f"gh api graphql a echoue : {(err or out).strip()[:300]}")
    try:
        data = json.loads(out)
    except ValueError as exc:
        raise RuntimeError(f"reponse graphql illisible : {exc}") from exc
    if isinstance(data, dict) and data.get("errors"):
        raise RuntimeError(f"graphql a repondu des erreurs : {json.dumps(data['errors'])[:300]}")
    return data.get("data", {}).get("search", {})


def lire_evenements(
    lane: str, *, repo: str = REPO, runner: Runner | None = None, pages: int = 5
) -> tuple[list[tuple[str, str]], list[tuple[str, str]], int]:
    """Les evenements de la lane, lus a la source.

    Rend `(PRs, claims, claims_ouverts)` : pour chaque PR, le couple
    (`ouvertes` ou `fusionnees`, heure UTC) ; pour chaque claim d'issue, le
    couple (`claims`, heure UTC) ; et le nombre de claims encore ouverts.
    """
    prs: list[tuple[str, str]] = []
    claims: list[tuple[str, str]] = []
    claims_ouverts = 0
    requetes = (
        (
            f'repo:{repo} is:pr "lane {lane}" in:body',
            "pr",
        ),
        (
            f'repo:{repo} is:issue "{lane}" in:body "[CLAIMED]"',
            "issue",
        ),
    )
    for requete, nature in requetes:
        for _ in range(pages):
            donnees = _gh_json(requete, repo=repo, runner=runner)
            noeuds = donnees.get("nodes") or []
            if not noeuds:
                break
            for noeud in noeuds:
                corps = noeud.get("body") or ""
                if nature == "pr":
                    if attribuer_lane(corps) != lane:
                        continue
                    heure = _heure(noeud.get("createdAt"))
                    if heure:
                        prs.append(("ouvertes", heure))
                    heure = _heure(noeud.get("mergedAt"))
                    if heure:
                        prs.append(("fusionnees", heure))
                else:
                    if not CLAIM_RE.search(corps):
                        continue
                    if not LANE_RE.search(corps):
                        continue
                    heure = _heure(noeud.get("createdAt"))
                    if heure:
                        claims.append(("claims", heure))
                    etat = (corps or "").lower()
                    if "[released]" not in etat and "[delivered]" not in etat:
                        claims_ouverts += 1
            if not donnees.get("pageInfo", {}).get("hasNextPage"):
                break
    return prs, claims, claims_ouverts


def main(argv: list[str] | None = None) -> int:
    parseur = argparse.ArgumentParser(
        description="Mesure de la resilience d'une lane (ligne horaire + seuil d'alerte)."
    )
    parseur.add_argument("--lane", required=True, help="lane mesuree, `machine:workspace`")
    parseur.add_argument("--heures", type=int, default=26, help="fenetre horaire (defaut : 26 h)")
    parseur.add_argument("--seuil", type=float, default=0.5, help="part de la moyenne (defaut : 0,5)")
    parseur.add_argument("--json", action="store_true", help="sortie JSON")
    parseur.add_argument(
        "--alerte-seule",
        action="store_true",
        help="n'imprimer que la ligne d'alerte (silence sinon)",
    )
    args = parseur.parse_args(argv)

    maintenant = datetime.now(timezone.utc)
    try:
        prs, claims, claims_ouverts = lire_evenements(args.lane)
    except RuntimeError as exc:
        print(f"LANE-RESILIENCE : mesure impossible : {exc}", file=sys.stderr)
        return 1
    series = _replier_heures(prs + claims, maintenant, args.heures)
    verdicts = [
        surveiller(series, "ouvertes", maintenant, seuil=args.seuil),
        surveiller(series, "fusionnees", maintenant, seuil=args.seuil),
    ]
    rapport = {
        "lane": args.lane,
        "mesure": maintenant.strftime("%Y-%m-%dT%H:%M:%SZ"),
        "claims_ouverts": claims_ouverts,
        "series": series,
        "verdicts": verdicts,
        "alerte": any(v["seuil_franchi"] for v in verdicts),
    }
    if args.json:
        print(json.dumps(rapport, sort_keys=True, indent=2))
    else:
        for verdict in verdicts:
            if verdict["seuil_franchi"]:
                print(
                    f"ALERTE lane {args.lane} : {verdict['serie']} -- "
                    f"{verdict['raison']}"
                )
        if not args.alerte_seule:
            print(ligne_rapport(args.lane, verdicts))
            print(f"claims ouverts : {claims_ouverts}")
    return 2 if rapport["alerte"] else 0


if __name__ == "__main__":
    raise SystemExit(main())
