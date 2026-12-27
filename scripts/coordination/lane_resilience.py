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
  * la **file de grains** : les claims encore ouverts de la lane ;
  * un **seuil d'alerte** : sur les deux dernieres heures COMPLETES, une serie
    en dessous de la MOITIE de sa moyenne sur les 24 heures precedentes est
    signalee.

L'etat d'une lane est lu la ou il fait foi : le tag `Grain:` du corps des PRs
(il porte la lane) et les commentaires `[CLAIMED]` de ses issues. Rien n'est
devine, rien n'est demande a un humain.

Trois garanties de mesure (reponses a la revue du 22/12, qui reproduisait les
faux chiffres du body) :

  * **lecture bornee** : les PRs sont cherchees par fenetre de dates, TRIEES
    (`sort:updated-desc`) et lues page par page jusqu'a la derniere page. La
    premiere version lisait 100 PRs sur 1 613, choisies par pertinence, et ne
    le disait pas ;
  * **lecture incomplete = exit 1** : plafond de pages atteint ou curseur
    absent, l'organe leve et sort en 1 -- il ne forge aucun verdict ;
  * **les claims sont lus dans les COMMENTAIRES** : un claim est un
    commentaire d'issue, jamais un corps d'issue. La reduction passe par la
    grammaire canonique (`claim_grammar`), la meme que
    `claims_sans_avancee.py` ;
  * **une issue fermee ne porte plus de claim** : l'etat des issues se lit a la
    source (`gh_snapshot.fetch_open_issues`), et une issue fermee est ecartee
    du compte comme de la ligne horaire.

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
from pathlib import Path
from typing import Callable, Iterable, Sequence

# Les imports canoniques de la flotte : l'extracteur de lane
# (`grain_tag_parse`, le lecteur unique -- #9485), la grammaire de claim
# (`claim_grammar`) et le lecteur de commentaires (`gh_snapshot`). Les
# dossiers sont AJOUTES en fin de `sys.path`, jamais inseres en tete : un
# module de meme nom ailleurs dans le chemin doit rester prioritaire.
sys.path.append(str(Path(__file__).resolve().parents[1]))
sys.path.append(str(Path(__file__).resolve().parent))

import claim_grammar  # noqa: E402
import gh_snapshot  # noqa: E402
from grain_tag_parse import extract_lane, parse_grain_tag  # noqa: E402

#: Le depot mesure.
REPO = "jsboige/CoursIA"

#: La page de l'API search.
PAGE = 100

#: Plafond de pages lues. Au-dela, la lecture est INCOMPLETE : l'organe sort
#: en 1 plutot que de compter un echantillon comme s'il etait le tout.
PAGES_MAX = 10

#: La fenetre de reference : le nombre d'heures COMPLETES comparees a la
#: situation actuelle. Elle s'ajuste a la fenetre demandee (`--heures`).
HEURES_REFERENCE = 24

#: Les heures surveillees : les `HEURES_SURVEILLEES` dernieres heures
#: COMPLETES. L'heure en cours est PARTIELLE : elle ne compte ni dans la
#: serie comparee, ni dans la moyenne de reference -- compter cinq minutes
#: comme une heure entiere deflait le rythme mesure.
HEURES_SURVEILLEES = 2

#: Paremption d'un claim : au-dela, il n'est plus un grain en cours (la regle
#: de la flotte, `check_lane_claim.py --stale-threshold`).
PEREMPTION_HEURES = 48.0

#: Nombre minimal d'evenements ATTENDUS sur la fenetre surveillee. En dessous,
#: la comparaison n'a pas de signal : 0,54 fusion/h sur 2 h fait 1,08 attendu,
#: et une panne comme un rythme normal y sont indistinguables.
ATTENDU_MINI = 2.0

#: Le tag de grain -- premiere ligne du body d'une PR ; il porte la lane
#: (`Grain: <TIER>/<GENRE> -- lane <machine:workspace> -- prev: ...`).
GRAIN_LIGNE_RE = re.compile(
    r"^[ \t]*(?:#{1,6}[ \t]*|-[ \t]+)?Grain[: \t]+[A-Za-z]+[ \t]*/[ \t]*[A-Za-z0-9_-]+.*$",
    re.MULTILINE | re.IGNORECASE,
)


def attribuer_lane(corps: str | None) -> str | None:
    """La lane d'un corps de PR, lue dans son tag `Grain:`.

    Le tag est l'autorite : un corps qui MENTIONNE une autre lane (un
    renvoi, un exemple) ne attribue rien. Les deux lectures sont les
    extracteurs CANONIQUES de la flotte (`grain_tag_parse`) : `parse_grain_tag`
    reconnait le tag, `extract_lane` lit le jeton de lane sur la LIGNE du
    tag -- une mention de lane dans la prose ne vaut pas attribution.
    """
    if not corps:
        return None
    tag = parse_grain_tag(corps)
    if tag is None:
        return None
    ligne = _ligne_grain(corps)
    if ligne is None:
        return tag.get("lane")
    return extract_lane(corps, ligne)


def _ligne_grain(corps: str) -> str | None:
    """La ligne du tag `Grain:` d'un corps, ou None."""
    trouve = GRAIN_LIGNE_RE.search(corps or "")
    return trouve.group(0).strip() if trouve else None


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


def _age_heures(stamp: str | None, maintenant: datetime) -> float | None:
    """L'age d'un horodatage, en heures, ou None si l'horodatage est illisible."""
    if not stamp:
        return None
    try:
        moment = datetime.fromisoformat(stamp.replace("Z", "+00:00"))
    except ValueError:
        return None
    if moment.tzinfo is None:
        moment = moment.replace(tzinfo=timezone.utc)
    return (maintenant - moment.astimezone(timezone.utc)).total_seconds() / 3600.0


def _bornes(maintenant: datetime, heures: int) -> list[str]:
    """Les heures COMPLETES de la fenetre, de la plus ancienne a la plus recente.

    L'heure en cours est partielle : elle n'entre pas dans la fenetre. A 12:30,
    la fenetre de 26 h couvre 10:00 (J-1) .. 11:00 -- pas 12:00, qui ne compte
    que trente minutes.
    """
    courante = maintenant.replace(minute=0, second=0, microsecond=0)
    debut = courante - timedelta(hours=heures)
    return [
        (debut + timedelta(hours=i)).strftime("%Y-%m-%dT%H") for i in range(heures)
    ]


def _replier_heures(
    evenements: Iterable[tuple[str, str]], heures: Sequence[str]
) -> dict[str, dict[str, int]]:
    """Replie des evenements (cle, heure) sur les heures de la fenetre.

    Rend, pour chaque heure, le compte des evenements de chaque cle. Une heure
    sans evenement est presente avec un compte nul : une serie horaire qui
    n'a pas de trous distingue « rien ne s'est passe » de « on ne sait pas ».
    """
    series = {
        heure: {"ouvertes": 0, "fusionnees": 0, "claims": 0} for heure in heures
    }
    for cle, heure in evenements:
        if heure in series:
            series[heure][cle] = series[heure].get(cle, 0) + 1
    return series


def surveiller(
    series: dict[str, dict[str, int]],
    cle: str,
    heures_surveillees: Sequence[str],
    heures_reference: Sequence[str],
    *,
    seuil: float = 0.5,
    attendu_mini: float = ATTENDU_MINI,
) -> dict[str, object]:
    """Verdict de surveillance d'une serie.

    Rend ``serie``, ``moyenne_reference`` (le rythme horaire de reference),
    ``recent`` (le compte sur les dernieres heures surveillees),
    ``recent_par_heure``, ``seuil_franchi`` et ``raison``.

    La comparaison se fait **entre des rythmes** : le rythme horaire des
    heures surveillees contre le seuil applique au rythme horaire de
    reference -- un total et une moyenne ne sont pas comparables.

    L'alerte exige en outre un **minimum de signal** : si la reference
    annonce moins de ``attendu_mini`` evenements sur la fenetre surveillee,
    une absence n'est pas une panne (0,54 / h sur 2 h fait 1,08 attendu).
    """
    recent = sum(int(series.get(heure, {}).get(cle, 0)) for heure in heures_surveillees)
    recent_par_heure = recent / len(heures_surveillees) if heures_surveillees else 0.0
    total_reference = sum(int(series.get(heure, {}).get(cle, 0)) for heure in heures_reference)
    reference = total_reference / len(heures_reference) if heures_reference else 0.0
    attendu = reference * len(heures_surveillees)
    signal_faible = attendu < attendu_mini
    franchi = (
        bool(heures_surveillees)
        and bool(heures_reference)
        and reference > 0
        and recent_par_heure < seuil * reference
        and not signal_faible
    )
    raison = ""
    if franchi:
        raison = (
            f"{recent_par_heure:.2f} / h sur {len(heures_surveillees)} h, sous la moitie "
            f"de la moyenne ({reference:.2f} / h sur {len(heures_reference)} h)"
        )
    elif signal_faible and reference > 0:
        raison = (
            f"reference faible ({reference:.2f} / h sur {len(heures_reference)} h) : "
            f"{attendu:.2f} evenement(s) attendu(s) sur {len(heures_surveillees)} h, "
            f"minimum {attendu_mini} -- pas d'alerte"
        )
    return {
        "serie": cle,
        "moyenne_reference": round(reference, 3),
        "recent": recent,
        "recent_par_heure": round(recent_par_heure, 3),
        "heures_surveillees": len(heures_surveillees),
        "heures_reference": len(heures_reference),
        "attendu": round(attendu, 3),
        "attendu_mini": attendu_mini,
        "signal_faible": bool(signal_faible),
        "seuil": seuil,
        "seuil_franchi": bool(franchi),
        "raison": raison,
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

#: La requete de recherche : une page, avec le curseur de fin de page.
REQUETE_PR = (
    "query($q:String!,$after:String){ search(query:$q, type:ISSUE, first:100, after:$after)"
    "{ issueCount pageInfo{ hasNextPage endCursor } nodes{ ... on PullRequest"
    "{ number createdAt mergedAt body url } } } }"
)


def _runner_par_defaut(argv: Sequence[str], args: Sequence[str]) -> tuple[int, str, str]:
    proc = subprocess.run(
        [*argv, *args], capture_output=True, text=True, encoding="utf-8", errors="replace"
    )
    return proc.returncode, proc.stdout or "", proc.stderr or ""


def _gh_json(
    requete: str, *, after: str | None = None, runner: Runner | None = None
) -> dict:
    """La connexion de recherche d'une requete GraphQL (une page)."""
    if runner is None:
        runner = _runner_par_defaut
    argv = ["gh", "api", "graphql", "-f", f"query={REQUETE_PR}", "-f", f"q={requete}"]
    args: list[str] = []
    if after:
        args.extend(["-F", f"after={after}"])
    code, out, err = runner(argv, args)
    if code != 0:
        raise RuntimeError(f"gh api graphql a echoue : {(err or out).strip()[:300]}")
    try:
        data = json.loads(out)
    except ValueError as exc:
        raise RuntimeError(f"reponse graphql illisible : {exc}") from exc
    if isinstance(data, dict) and data.get("errors"):
        raise RuntimeError(f"graphql a repondu des erreurs : {json.dumps(data['errors'])[:300]}")
    connexion = (data.get("data") or {}).get("search")
    if not isinstance(connexion, dict):
        raise RuntimeError("reponse graphql sans connexion de recherche")
    return connexion


def chercher_prs(
    span_heures: float,
    maintenant: datetime,
    *,
    repo: str = REPO,
    runner: Runner | None = None,
    pages_max: int = PAGES_MAX,
) -> list[dict]:
    """Les PRs mises a jour dans la fenetre, lues page par page.

    La recherche est BORNEE par dates (`updated:`), TRIEE
    (`sort:updated-desc`) et PAGINEE : le curseur de fin de page est suivi
    jusqu'a la derniere page. C'est le meme choix que
    `production_feed.fetch_recent_prs` : le tri rend la lecture un instantane,
    une PR mise a jour pendant la pagination remonte vers la premiere page et
    sort de la fenetre lue -- le cycle suivant la prendra.

    Une lecture INCOMPLETE (plafond de pages atteint, curseur absent) leve :
    l'appelant sort en 1, il ne forge aucun verdict. La recherche GitHub
    plafonne a 1 000 resultats pagines : le total attendu (`issueCount`) est
    compare au nombre de noeuds lus, et une troncature muette leve aussi.
    """
    cutoff = (maintenant - timedelta(hours=span_heures)).strftime("%Y-%m-%dT%H:%M:%SZ")
    borne = maintenant.strftime("%Y-%m-%dT%H:%M:%SZ")
    requete = f"repo:{repo} is:pr updated:{cutoff}..{borne} sort:updated-desc"
    noeuds: list[dict] = []
    vus: set[int] = set()
    after: str | None = None
    issue_count: int | None = None
    lus = 0
    for _ in range(pages_max):
        connexion = _gh_json(requete, after=after, runner=runner)
        bruts = connexion.get("nodes") or []
        lus += len(bruts)
        if issue_count is None:
            candidat = connexion.get("issueCount")
            if isinstance(candidat, int):
                issue_count = candidat
        for noeud in bruts:
            numero = noeud.get("number")
            if numero in vus:
                continue
            vus.add(numero)
            noeuds.append(noeud)
        page = connexion.get("pageInfo") or {}
        if not page.get("hasNextPage"):
            if issue_count is not None and lus < issue_count:
                raise RuntimeError(
                    f"lecture des PRs tronquee : {lus} PRs lues pour {issue_count} "
                    "attendues (la recherche GitHub plafonne a 1 000 resultats)"
                )
            return noeuds
        after = page.get("endCursor")
        if not after:
            raise RuntimeError("pagination graphql incomplete : endCursor absent")
    raise RuntimeError(
        f"lecture des PRs incomplete : plafond de {pages_max} pages "
        f"({pages_max * PAGE} resultats) atteint"
    )


def lire_commentaires(
    repo: str, maintenant: datetime, *, peremption_heures: float = PEREMPTION_HEURES
) -> dict[int, list[dict]]:
    """Les commentaires d'issue modifies depuis la fenetre de peremption.

    Le point d'entree est celui de la flotte (`gh_snapshot`, un seul appel
    pagine sur `repos/<repo>/issues/comments`, avec `since=`) : les
    commentaires de PR sont exclus, les commentaires d'issue sont regroupes
    par numero.
    """
    since = (maintenant - timedelta(hours=peremption_heures + 1)).strftime(
        "%Y-%m-%dT%H:%M:%SZ"
    )
    try:
        return gh_snapshot.fetch_repo_comments_since(repo, since=since)
    except Exception as exc:  # noqa: BLE001 -- toute panne de lecture est une lecture impossible
        raise RuntimeError(f"lecture des commentaires impossible : {exc}") from exc


def lire_issues_ouvertes(repo: str) -> dict[int, dict]:
    """Les issues ENCORE ouvertes du depot ; la lecture qui echoue leve.

    Une issue fermee ne porte plus de claim actif : la lane n'y tient rien.
    L'etat de l'issue se lit a la source (`gh_snapshot.fetch_open_issues`,
    une seule lecture paginee), et une lecture impossible est une mesure
    impossible -- l'organe leve plutot que de forger un nombre.
    """
    try:
        return gh_snapshot.fetch_open_issues(repo)
    except Exception as exc:  # noqa: BLE001 -- toute panne de lecture est une lecture impossible
        raise RuntimeError(f"lecture des issues ouvertes impossible : {exc}") from exc


def claims_de_la_lane(
    lane: str,
    commentaires_par_issue: dict[int, list[dict]],
    maintenant: datetime,
    *,
    peremption_heures: float = PEREMPTION_HEURES,
    issues_ouvertes: set[int] | None = None,
) -> tuple[list[tuple[str, str]], int]:
    """Les claims de la lane, reduits par la grammaire canonique.

    Un claim est un **commentaire** d'issue : le corps d'une issue ne porte
    jamais de claim. La reduction passe par `claim_grammar` (le reducteur
    `compute_active_claims`), la meme grammaire que `claims_sans_avancee.py`.

    `issues_ouvertes` porte les numeros d'issues encore ouvertes ; une issue
    fermee est ecartee entierement (ni evenement, ni compte) : la lane n'y
    tient plus de claim, meme si son commentaire de claim est recent.
    `None` = pas de filtre.

    Rend ``(evenements, claims_ouverts)`` :
      * `evenements` : un couple ``("claims", heure UTC)`` par claim OUVERT par
        la lane dans la fenetre lue ;
      * `claims_ouverts` : le nombre d'issues sur lesquelles la lane tient
        encore un claim (actif ET non perime).
    """
    evenements: list[tuple[str, str]] = []
    ouverts = 0
    for numero, commentaires in (commentaires_par_issue or {}).items():
        if issues_ouvertes is not None and numero not in issues_ouvertes:
            # Issue fermee : la lane n'y tient plus de claim. Elle est
            # ecartee entierement -- ni evenement, ni compte.
            continue
        payload = {"number": numero, "comments": commentaires}
        evs = claim_grammar._sort_events(payload)
        if not evs:
            continue
        actifs, _ = claim_grammar.compute_active_claims(evs, pr_states={})
        actif = actifs.get(lane)
        if actif is not None:
            age = _age_heures(actif.created_at, maintenant)
            if age is not None and age < peremption_heures:
                ouverts += 1
        for ev in evs:
            if ev.lane != lane or not ev.is_open:
                continue
            heure = _heure(ev.created_at)
            if heure:
                evenements.append(("claims", heure))
    return evenements, ouverts


def lire_evenements(
    lane: str,
    *,
    maintenant: datetime | None = None,
    repo: str = REPO,
    runner: Runner | None = None,
    pages_max: int = PAGES_MAX,
    span_heures: float = HEURES_SURVEILLEES + HEURES_REFERENCE + 1,
    peremption_heures: float = PEREMPTION_HEURES,
    fetch_comments=None,
    fetch_issues=None,
) -> tuple[list[tuple[str, str]], list[tuple[str, str]], int]:
    """Les evenements de la lane, lus a la source.

    Rend `(PRs, claims, claims_ouverts)` : pour chaque PR, le couple
    (`ouvertes` ou `fusionnees`, heure UTC) ; pour chaque claim ouvert de la
    lane, le couple (`claims`, heure UTC) ; et le nombre de claims encore
    ouverts.

    Une lecture impossible (API muette, pagination incomplete, issue absente
    de la reponse) leve : l'appelant sort en 1. L'etat des issues se lit
    aussi a la source : seules les issues ENCORE ouvertes portent un claim.
    """
    maintenant = maintenant or datetime.now(timezone.utc)
    prs: list[tuple[str, str]] = []
    for noeud in chercher_prs(
        span_heures, maintenant, repo=repo, runner=runner, pages_max=pages_max
    ):
        if attribuer_lane(noeud.get("body") or "") != lane:
            continue
        heure = _heure(noeud.get("createdAt"))
        if heure:
            prs.append(("ouvertes", heure))
        heure = _heure(noeud.get("mergedAt"))
        if heure:
            prs.append(("fusionnees", heure))
    lecteur = fetch_comments or lire_commentaires
    commentaires = lecteur(repo, maintenant, peremption_heures=peremption_heures)
    lecteur_issues = fetch_issues or lire_issues_ouvertes
    issues_ouvertes = set(lecteur_issues(repo))
    claims, claims_ouverts = claims_de_la_lane(
        lane, commentaires, maintenant, peremption_heures=peremption_heures,
        issues_ouvertes=issues_ouvertes,
    )
    return prs, claims, claims_ouverts


def main(argv: list[str] | None = None) -> int:
    parseur = argparse.ArgumentParser(
        description="Mesure de la resilience d'une lane (ligne horaire + seuil d'alerte)."
    )
    parseur.add_argument("--lane", required=True, help="lane mesuree, `machine:workspace`")
    parseur.add_argument(
        "--heures", type=int, default=26, help="fenetre d'heures COMPLETES (defaut : 26 h)"
    )
    parseur.add_argument("--seuil", type=float, default=0.5, help="part de la moyenne (defaut : 0,5)")
    parseur.add_argument(
        "--attendu-mini",
        type=float,
        default=ATTENDU_MINI,
        help="evenements attendus minimum sur la fenetre surveillee (defaut : 2)",
    )
    parseur.add_argument("--json", action="store_true", help="sortie JSON")
    parseur.add_argument(
        "--alerte-seule",
        action="store_true",
        help="n'imprimer que la ligne d'alerte (silence sinon)",
    )
    args = parseur.parse_args(argv)

    maintenant = datetime.now(timezone.utc)
    try:
        prs, claims, claims_ouverts = lire_evenements(
            args.lane, maintenant=maintenant, repo=REPO, span_heures=args.heures + 1
        )
    except RuntimeError as exc:
        print(f"LANE-RESILIENCE : mesure impossible : {exc}", file=sys.stderr)
        return 1
    heures = _bornes(maintenant, args.heures)
    series = _replier_heures(prs + claims, heures)
    surveillees = heures[-HEURES_SURVEILLEES:]
    reference = heures[:-HEURES_SURVEILLEES]
    verdicts = [
        surveiller(
            series, "ouvertes", surveillees, reference,
            seuil=args.seuil, attendu_mini=args.attendu_mini,
        ),
        surveiller(
            series, "fusionnees", surveillees, reference,
            seuil=args.seuil, attendu_mini=args.attendu_mini,
        ),
    ]
    rapport = {
        "lane": args.lane,
        "mesure": maintenant.strftime("%Y-%m-%dT%H:%M:%SZ"),
        "fenetre_heures": args.heures,
        "heures_surveillees": len(surveillees),
        "heures_reference": len(reference),
        "peremption_heures": PEREMPTION_HEURES,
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
