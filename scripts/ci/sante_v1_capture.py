#!/usr/bin/env python3
"""Sante v1 — capture, echantillonnage et trajectoires (#32605, pli 2).

Le protocole v1 est ecrit dans le body de l'EPIC #32605 ; il est repris ici
mot pour mot, et l'echantillon qu'il decrit est reproduit, pas recopie :

- trois fenetres UTC de **creation** d'issues (bornes incluses) :
  2026-09-01..2026-09-07, 2026-10-19..2026-10-25, 2026-12-01..2026-12-07 ;
- deux etats par fenetre (closed, open), pagination verifiee ;
- classement par titre : minuscules, accents retires, **premiere** expression
  reguliere qui correspond dans cet ordre ;
- tirage exploratoire reproductible : par famille, 3 cas pour septembre, 3 pour
  octobre, 4 pour decembre, dans l'ordre croissant du SHA-256 de la chaine
  UTF-8 ``coursia-sante-v1:N`` ; en cas de manque, on complete dans la meme
  famille, toutes periodes confondues, par le meme ordre ;
- les issues hors motif sont denombrees a part et ne sont jamais tirees.

Ce que ce module ajoute au protocole : la **decomposition du cout de
gouvernance**. Pour chaque issue de l'echantillon, on releve les evenements
(commentaires, references croisees) et l'on mesure :

- le delai total (creation -> fermeture) ;
- la derive entre le **dernier geste** et la fermeture ;
- le temps passe dans des tranches d'inactivite (gap entre deux gestes
  consecutifs) ;
- le nombre de **reprises** (tranches d'activite distinctes) ;
- la part des evenements produits par des bots (maintenance des controles) ;
- la couverture des traces (commentaire, PR referencee, marqueur DELIVERED).

Commandes :

    python scripts/ci/sante_v1_capture.py --listes            # capture brute -> JSON
    python scripts/ci/sante_v1_capture.py --echantillon <json> # tirage + trajectoires
    python scripts/ci/sante_v1_capture.py --self-test          # controles internes

Le module ne lit que l'API GitHub via ``gh`` ; il n'ecrit rien dans le depot
que les artefacts explicitement demandes.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import re
import subprocess
import sys
import unicodedata
from datetime import datetime, timezone
from pathlib import Path
from typing import Any, Iterable

REPO = "jsboige/CoursIA"
PROTOCOLE = "coursia-sante-v1"

#: Familles du protocole v1, dans l'ordre de precedence du classement.
FAMILLES: tuple[tuple[str, str], ...] = (
    ("Portages", r"rust|jumeau|portage|parite|twin"),
    (
        "Gouvernance",
        r"\bci\b|harnais|guard|workflow|ratchet|coordination|lane|picker|"
        r"preflight|garde|outillage|script",
    ),
    (
        "Consolidation",
        r"consolid|renomm|deplac|migration|restruct|doublon|redress|"
        r"reorganis|reclasse|navigation|scission|decoup",
    ),
    (
        "Recherche",
        r"lean|preuve|theoreme|prover|ict|experience|recherche|backtest|"
        r"ablation|benchmark",
    ),
    (
        "Creation pedagogique",
        r"creat|nouveau|nouvelle|ajout|accretion|capstone|extension|enrich|"
        r"conception",
    ),
)

#: Fenetres (bornes incluses) et quota par famille et par periode.
FENETRES: tuple[tuple[str, str, int], ...] = (
    ("2026-09-01", "2026-09-07", 3),
    ("2026-10-19", "2026-10-25", 3),
    ("2026-12-01", "2026-12-07", 4),
)

#: Cas historiques hors echantillon, cites par l'EPIC.
CAS_HISTORIQUES: tuple[int, ...] = (17066, 11044, 32290, 32232)

#: Seuil (heures) au-dela duquel une tranche sans geste est comptee comme
#: inactivite. 24 h : un cycle de lane ; en deca, l'ecart se compte en
#: continuite de travail.
SEUIL_INACTIVITE_H = 24.0

#: Acteurs automatises : leurs evenements sont de la maintenance de controles,
#: pas du travail de fond.
MARQUEURS_BOT = ("[bot]", "github-actions", "clusterManager-Myia", "Hermes")


# --------------------------------------------------------------------------
# normalisation et classement
# --------------------------------------------------------------------------
def normaliser(titre: str) -> str:
    """Minuscules, accents retires, espaces contractes."""
    sans_accents = unicodedata.normalize("NFKD", titre)
    sans_accents = "".join(c for c in sans_accents if not unicodedata.combining(c))
    return re.sub(r"\s+", " ", sans_accents.lower()).strip()


def classer(titre: str) -> str:
    """Famille du protocole, ou ``Hors motif``.

    La premiere expression reguliere qui correspond gagne ; l'ordre de
    ``FAMILLES`` est celui du protocole.
    """
    texte = normaliser(titre)
    for nom, motif in FAMILLES:
        if re.search(motif, texte, flags=re.IGNORECASE):
            return nom
    return "Hors motif"


def cle_tirage(numero: int) -> str:
    """Empreinte SHA-256 de ``coursia-sante-v1:N`` (N sans diese)."""
    return hashlib.sha256(f"{PROTOCOLE}:{numero}".encode("utf-8")).hexdigest()


# --------------------------------------------------------------------------
# capture
# --------------------------------------------------------------------------
def _gh(args: list[str]) -> str:
    proc = subprocess.run(
        ["gh", *args], capture_output=True, text=True, encoding="utf-8"
    )
    if proc.returncode != 0:
        raise RuntimeError(f"gh {' '.join(args)} : {proc.stderr.strip()}")
    return proc.stdout


def requete_issues(debut: str, fin: str, etat: str) -> tuple[list[dict], int]:
    """Issues creees dans la fenetre, tous motifs, pagination complete.

    Renvoie (issues, total_count). Le total est compare au nombre recu :
    un ecart signale une lecture incomplete.
    """
    q = f"repo:{REPO} is:issue is:{etat} created:{debut}..{fin}"
    total = int(
        _gh(["api", "search/issues", "-X", "GET", "-f", f"q={q}", "--jq", ".total_count"])
    )
    brut = _gh(
        [
            "api",
            "search/issues",
            "-X",
            "GET",
            "-f",
            f"q={q}",
            "-f",
            "per_page=100",
            "--paginate",
            "--jq",
            ".items[] | {number, title, created_at, closed_at, state, "
            "state_reason, comments, labels: [.labels[].name]} | @json",
        ]
    )
    issues = [json.loads(ligne) for ligne in brut.splitlines() if ligne.strip()]
    return issues, total


def evenements(numero: int) -> dict[str, Any]:
    """Evenements d'une issue : commentaires et references croisees.

    ``commentaires`` : (created_at, login, corps tronque a 400 caracteres).
    ``prs`` : numeros de PR referencees, avec leur etat au moment de la
    capture. GitHub classe aussi les renvois venus d'une autre **issue** sous
    ``cross-referenced`` : ils sont ecartes, sans quoi une issue souvent citee
    passe pour une issue a beaucoup de PR.
    """
    commentaires: list[tuple[str, str, str]] = []
    corps = _gh(
        [
            "api",
            f"repos/{REPO}/issues/{numero}/comments",
            "--paginate",
            "--jq",
            '.[] | {created_at, login: .user.login, body: (.body // "")[0:400]} | @json',
        ]
    )
    for ligne in corps.splitlines():
        if not ligne.strip():
            continue
        item = json.loads(ligne)
        commentaires.append((item["created_at"], item["login"], item["body"]))

    prs: dict[int, dict[str, Any]] = {}
    evenements_bruts = _gh(
        [
            "api",
            f"repos/{REPO}/issues/{numero}/timeline",
            "-H",
            "Accept: application/vnd.github+json",
            "--paginate",
            "--jq",
            ".[] | select(.event == \"cross-referenced\") | "
            "{created_at, num: .source.issue.number, state: .source.issue.state, "
            "est_pr: (.source.issue.pull_request != null), "
            "merged: .source.issue.pull_request.merged_at, "
            "title: .source.issue.title} | @json",
        ]
    )
    for ligne in evenements_bruts.splitlines():
        if not ligne.strip():
            continue
        item = json.loads(ligne)
        if not item["est_pr"]:
            continue
        prs[item["num"]] = {
            "numero": item["num"],
            "state": item["state"],
            "merged_at": item.get("merged"),
            "titre": item.get("title") or "",
        }
    return {"commentaires": commentaires, "prs": prs}


# --------------------------------------------------------------------------
# echantillonnage
# --------------------------------------------------------------------------
def echantillonner(issues: list[dict]) -> dict[str, Any]:
    """Tirage du protocole v1 sur une capture (toutes fenetres, tous etats).

    ``issues`` : liste de dicts {number, title, created_at, ...} ; le champ
    ``_fenetre`` est ajoute par l'appelant pour distinguer les periodes.
    """
    par_fenettre: dict[str, list[dict]] = {}
    for issue in issues:
        par_fenettre.setdefault(issue["_fenetre"], []).append(issue)

    familles_presentes = {nom for nom, _ in FAMILLES}
    par_famille_fenettre: dict[tuple[str, str], list[dict]] = {}
    hors_motif: dict[str, int] = {}
    for fenetre, lot in par_fenettre.items():
        hors_motif[fenetre] = 0
        for issue in lot:
            famille = classer(issue["title"])
            if famille == "Hors motif":
                hors_motif[fenetre] += 1
                continue
            par_famille_fenettre.setdefault((famille, fenetre), []).append(issue)

    def tries(lot: list[dict]) -> list[dict]:
        return sorted(lot, key=lambda i: (cle_tirage(i["number"]), i["number"]))

    tirages: list[dict] = []
    for famille in sorted(familles_presentes):
        for debut, fin, quota in FENETRES:
            cle = (famille, f"{debut}..{fin}")
            deja = {i["number"] for i in tirages}
            candidats = [
                issue
                for issue in tries(par_famille_fenettre.get(cle, []))
                if issue["number"] not in deja
            ]
            pris = candidats[:quota]
            manquants = quota - len(pris)
            complet = 0
            if manquants > 0:
                # complement dans la meme famille, toutes periodes confondues,
                # par le meme ordre d'empreinte
                exclure = deja | {i["number"] for i in pris}
                autres: list[dict] = []
                for (f, fen), lot in par_famille_fenettre.items():
                    if f != famille:
                        continue
                    for issue in tries(lot):
                        if issue["number"] not in exclure:
                            autres.append(issue)
                for issue in sorted(
                    autres, key=lambda i: (cle_tirage(i["number"]), i["number"])
                ):
                    if manquants <= 0:
                        break
                    pris.append(issue)
                    manquants -= 1
                    complet += 1
            for issue in pris:
                tirages.append(
                    {
                        "number": issue["number"],
                        "title": issue["title"],
                        "created_at": issue["created_at"],
                        "closed_at": issue.get("closed_at"),
                        "state": issue.get("state"),
                        "state_reason": issue.get("state_reason"),
                        "comments": issue.get("comments", 0),
                        "famille": famille,
                        "fenetre": f"{debut}..{fin}",
                        "complement": issue["_fenetre"] != f"{debut}..{fin}",
                        "quota_comble": complet,
                    }
                )
    tirages.sort(key=lambda i: (i["fenetre"], i["famille"], cle_tirage(i["number"])))
    return {
        "echantillon": tirages,
        "hors_motif": hors_motif,
        "total_tire": len(tirages),
    }


# --------------------------------------------------------------------------
# trajectoires
# --------------------------------------------------------------------------
def _ts(valeur: str) -> datetime:
    return datetime.fromisoformat(valeur.replace("Z", "+00:00"))


def _h(debut: datetime, fin: datetime) -> float:
    return round((fin - debut).total_seconds() / 3600.0, 2)


def est_bot(login: str) -> bool:
    return any(marqueur.lower() in login.lower() for marqueur in MARQUEURS_BOT)


def trajectoire(issue: dict, evenements_issue: dict) -> dict[str, Any]:
    """Mesures de gouvernance d'une issue."""
    commentaires = evenements_issue["commentaires"]
    prs = evenements_issue["prs"]

    gestes: list[datetime] = []
    if issue.get("created_at"):
        gestes.append(_ts(issue["created_at"]))
    for cree, _login, _corps in commentaires:
        gestes.append(_ts(cree))
    gestes.sort()

    fermee = _ts(issue["closed_at"]) if issue.get("closed_at") else None
    # Des commentaires peuvent etre poses apres la fermeture : ils ne font pas
    # partie de la trajectoire. On les compte a part et on borne les gestes a
    # la fermeture, sans quoi la derive devient negative et l'inactivite
    # depasse le delai total (mesure sur #14167, #14032).
    apres_fermeture = 0
    if fermee:
        gestes_avant = [g for g in gestes if g <= fermee]
        apres_fermeture = len(gestes) - len(gestes_avant)
        gestes = gestes_avant
    dernier = gestes[-1] if gestes else None

    delai_total = _h(_ts(issue["created_at"]), fermee) if fermee else None
    derive_fermeture = _h(dernier, fermee) if (dernier and fermee) else None

    # tranches d'activite : groupes de gestes separes par plus de SEUIL_INACTIVITE_H
    inactivity: list[float] = []
    tranches = 1 if gestes else 0
    for precedent, suivant in zip(gestes, gestes[1:]):
        ecart = (suivant - precedent).total_seconds() / 3600.0
        if ecart > SEUIL_INACTIVITE_H:
            inactivity.append(round(ecart, 2))
            tranches += 1

    total_gestes = len(commentaires)
    bots = sum(1 for _c, login, _b in commentaires if est_bot(login))
    fond = total_gestes - bots
    marqueurs = {
        "CLAIMED": 0,
        "DELIVERED": 0,
        "INFO": 0,
        "ACTION": 0,
        "RELEASED": 0,
    }
    for _c, _login, corps in commentaires:
        for marqueur in marqueurs:
            if marqueur in corps:
                marqueurs[marqueur] += 1

    return {
        "number": issue["number"],
        "titre": issue["title"],
        "famille": issue.get("famille"),
        "fenetre": issue.get("fenetre"),
        "state_reason": issue.get("state_reason"),
        "delai_total_h": delai_total,
        "derive_fermeture_h": derive_fermeture,
        "inactivite_totale_h": round(sum(inactivity), 2) if inactivity else 0.0,
        "tranches_inactivite": len(inactivity),
        "reprises": max(0, tranches - 1),
        "commentaires": total_gestes,
        "commentaires_apres_fermeture": apres_fermeture,
        "commentaires_bot": bots,
        "commentaires_fond": fond,
        "prs_referencees": len(prs),
        "prs_merged": sum(1 for p in prs.values() if p.get("merged_at")),
        "prs_non_mergees": sum(
            1 for p in prs.values() if not p.get("merged_at")
        ),
        "marqueurs": marqueurs,
        "couverture": {
            "commentaire": total_gestes > 0,
            "pr_referencee": len(prs) > 0,
            "delivered": marqueurs["DELIVERED"] > 0,
        },
    }


def mediane(valeurs: Iterable[float]) -> float | None:
    tri = sorted(v for v in valeurs if v is not None)
    if not tri:
        return None
    milieu = len(tri) // 2
    if len(tri) % 2:
        return round(tri[milieu], 2)
    return round((tri[milieu - 1] + tri[milieu]) / 2, 2)


def etendue(valeurs: Iterable[float]) -> float | None:
    tri = sorted(v for v in valeurs if v is not None)
    if not tri:
        return None
    return round(tri[-1] - tri[0], 2)


def agreger(trajectoires: list[dict]) -> dict[str, Any]:
    """Agregats par famille : medianes, dispersion, couverture des traces."""
    familles = sorted({t["famille"] for t in trajectoires if t.get("famille")})
    agregats: dict[str, Any] = {}
    for famille in familles:
        lot = [t for t in trajectoires if t.get("famille") == famille]
        agregats[famille] = {
            "effectif": len(lot),
            "delai_total_median_h": mediane(t["delai_total_h"] for t in lot),
            "delai_total_etendue_h": etendue(t["delai_total_h"] for t in lot),
            "derive_fermeture_median_h": mediane(
                t["derive_fermeture_h"] for t in lot
            ),
            "inactivite_median_h": mediane(t["inactivite_totale_h"] for t in lot),
            "reprises_median": mediane([float(t["reprises"]) for t in lot]),
            "commentaires_median": mediane([float(t["commentaires"]) for t in lot]),
            "commentaires_bot_median": mediane(
                [float(t["commentaires_bot"]) for t in lot]
            ),
            "prs_referencees_median": mediane(
                [float(t["prs_referencees"]) for t in lot]
            ),
            "couverture_commentaire": sum(
                1 for t in lot if t["couverture"]["commentaire"]
            ),
            "couverture_pr": sum(1 for t in lot if t["couverture"]["pr_referencee"]),
            "couverture_delivered": sum(
                1 for t in lot if t["couverture"]["delivered"]
            ),
            "closes_completed": sum(
                1 for t in lot if t.get("state_reason") == "completed"
            ),
        }
    return agregats


# --------------------------------------------------------------------------
# CLI
# --------------------------------------------------------------------------
def capturer() -> dict[str, Any]:
    """Capture brute des six listes, avec verification de pagination."""
    listes: dict[str, Any] = {}
    for debut, fin, _quota in FENETRES:
        fenetre = f"{debut}..{fin}"
        for etat in ("closed", "open"):
            issues, total = requete_issues(debut, fin, etat)
            for issue in issues:
                issue["_fenetre"] = fenetre
            listes[f"{fenetre}|{etat}"] = {
                "fenetre": fenetre,
                "etat": etat,
                "total_count": total,
                "recueillis": len(issues),
                "pagination_complete": len(issues) == total,
                "issues": issues,
            }
    return listes


def _ecrire_json(chemin: str, donnees: Any) -> None:
    Path(chemin).write_text(
        json.dumps(donnees, ensure_ascii=False, indent=1, sort_keys=True),
        encoding="utf-8",
    )


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--listes", help="ecrit la capture brute dans ce fichier")
    parser.add_argument("--echantillon", help="fichier de capture brute en entree")
    parser.add_argument("--sortie", help="fichier de sortie (mesures)")
    parser.add_argument("--self-test", action="store_true")
    parser.add_argument(
        "--trajectoires",
        help="mesures de gouvernance pour un echantillon (JSON de --sortie)",
    )
    parser.add_argument(
        "--mesures", help="fichier de sortie des trajectoires (JSON)"
    )
    args = parser.parse_args(argv)

    if args.self_test:
        return _self_test()

    if args.listes:
        listes = capturer()
        _ecrire_json(args.listes, listes)
        for cle, lot in sorted(listes.items()):
            print(
                f"{cle}: {lot['recueillis']}/{lot['total_count']} "
                f"pagination_complete={lot['pagination_complete']}"
            )
        return 0

    if args.echantillon:
        with open(args.echantillon, encoding="utf-8") as f:
            listes = json.load(f)
        issues = [i for lot in listes.values() for i in lot["issues"]]
        closes = [i for i in issues if i["state"] == "closed"]
        ouvertes = [i for i in issues if i["state"] == "open"]
        tirage = echantillonner(closes)
        comparaison = comparaison_ouvertes(ouvertes)
        if args.sortie:
            _ecrire_json(
                args.sortie, {**tirage, "comparaison_ouvertes": comparaison}
            )
        print(json.dumps(tirage["hors_motif"], ensure_ascii=False))
        print(f"tires={tirage['total_tire']} (closes={len(closes)})")
        print(f"comparaison_ouvertes={len(comparaison)}")
        for item in tirage["echantillon"]:
            print(f"{item['fenetre']}\t{item['famille']}\t#{item['number']}")
        for item in comparaison:
            print(f"OUVERTE\t{item['fenetre']}\t{item['famille']}\t#{item['number']}")
        return 0

    if args.trajectoires:
        with open(args.trajectoires, encoding="utf-8") as f:
            tirage = json.load(f)
        resultat = trajectoires(tirage["echantillon"])
        if args.mesures:
            _ecrire_json(args.mesures, resultat)
        print(json.dumps(resultat["agregats"], ensure_ascii=False, indent=1))
        return 0

    parser.print_help()
    return 2


def comparaison_ouvertes(issues: list[dict]) -> list[dict]:
    """Comparaison (a) du protocole : premier cas par famille et par fenetre.

    Meme cle de tri que le tirage ; aucune imputation si la cellule est vide.
    """
    cases: list[dict] = []
    for debut, fin, _quota in FENETRES:
        fenetre = f"{debut}..{fin}"
        par_famille: dict[str, list[dict]] = {}
        for issue in issues:
            if issue.get("_fenetre") != fenetre:
                continue
            famille = classer(issue["title"])
            if famille == "Hors motif":
                continue
            par_famille.setdefault(famille, []).append(issue)
        for famille, lot in sorted(par_famille.items()):
            premier = sorted(lot, key=lambda i: (cle_tirage(i["number"]), i["number"]))[0]
            cases.append(
                {
                    "number": premier["number"],
                    "title": premier["title"],
                    "created_at": premier["created_at"],
                    "famille": famille,
                    "fenetre": fenetre,
                    "comments": premier.get("comments", 0),
                }
            )
    return cases


def trajectoires(
    echantillon: list[dict], historiques: Iterable[int] = CAS_HISTORIQUES
) -> dict[str, Any]:
    """Trajectoires de gouvernance de l'echantillon et des cas historiques."""
    mesures: list[dict] = []
    for issue in echantillon:
        mesures.append(trajectoire(issue, evenements(issue["number"])))
    cas_historiques: list[dict] = []
    for numero in historiques:
        issue = {
            "number": numero,
            "title": "",
            "created_at": None,
            "closed_at": None,
            "state_reason": None,
            "famille": "Cas historique (hors echantillon)",
            "fenetre": "hors echantillon",
        }
        brut = _gh(
            [
                "api",
                f"repos/{REPO}/issues/{numero}",
                "--jq",
                "{number, title, created_at, closed_at, state, state_reason, "
                "comments: .comments} | @json",
            ]
        )
        issue.update(json.loads(brut))
        mesure = trajectoire(issue, evenements(numero))
        cas_historiques.append(mesure)
    return {
        "echantillon": mesures,
        "agregats": agreger(mesures),
        "cas_historiques": cas_historiques,
    }


def _self_test() -> int:
    echecs: list[str] = []

    def verifie(condition: bool, message: str) -> None:
        if not condition:
            echecs.append(message)

    # classement : la premiere famille qui correspond gagne
    verifie(classer("Portage Rust du carnet") == "Portages", "Portages")
    verifie(classer("Refonte du ratchet CI") == "Gouvernance", "Gouvernance")
    verifie(classer("Migration du dossier") == "Consolidation", "Consolidation")
    verifie(classer("Theoreme de Lean") == "Recherche", "Recherche")
    verifie(classer("Nouveau carnet") == "Creation pedagogique", "Creation")
    verifie(classer("Cafe") == "Hors motif", "Hors motif")
    # accents retires, casse ignoree
    verifie(classer("RÉNOMMAGE du fichier") == "Consolidation", "accents")
    # \bci\b : "ci" seul ne compte pas, "CI" dans un mot non plus
    verifie(classer("recit du projet") == "Hors motif", "ci dans un mot")

    # clef de tirage : SHA-256 de coursia-sante-v1:N
    attendu = hashlib.sha256(b"coursia-sante-v1:42").hexdigest()
    verifie(cle_tirage(42) == attendu, "cle de tirage")
    verifie(len(cle_tirage(1)) == 64, "longueur de l'empreinte")

    # echantillonnage : quotas 3/3/4 par famille
    issues = []
    for numero in range(1, 61):
        issues.append(
            {
                "number": numero,
                "title": f"Portage Rust numero {numero}",
                "created_at": "2026-09-02T00:00:00Z",
                "closed_at": "2026-09-05T00:00:00Z",
                "state": "closed",
                "state_reason": "completed",
                "comments": 2,
                "_fenetre": "2026-09-01..2026-09-07",
            }
        )
    tirage = echantillonner(issues)
    verifie(tirage["total_tire"] == 10, f"quota par famille (={tirage['total_tire']})")
    verifie(
        len({i["number"] for i in tirage["echantillon"]}) == tirage["total_tire"],
        "tirage sans doublon",
    )
    # les 3 premieres empreintes de la fenetre septembre
    attendus = sorted(issues, key=lambda i: cle_tirage(i["number"]))[:3]
    obtenus = [i for i in tirage["echantillon"] if i["fenetre"] == "2026-09-01..2026-09-07"]
    verifie(
        [i["number"] for i in obtenus] == [i["number"] for i in attendus],
        "ordre des empreintes",
    )

    # mediane et etendue
    verifie(mediane([1.0, 2.0, 3.0]) == 2.0, "mediane impaire")
    verifie(mediane([1.0, 2.0, 3.0, 4.0]) == 2.5, "mediane paire")
    verifie(mediane([]) is None, "mediane vide")
    verifie(etendue([1.0, 5.0]) == 4.0, "etendue")

    # trajectoire : deux gestes separes de plus de 24 h = une tranche d'inactivite
    issue = {
        "number": 1,
        "title": "x",
        "created_at": "2026-09-01T00:00:00Z",
        "closed_at": "2026-09-10T00:00:00Z",
        "state_reason": "completed",
        "famille": "Portages",
        "fenetre": "2026-09-01..2026-09-07",
    }
    evts = {
        "commentaires": [
            ("2026-09-01T01:00:00Z", "myia-po-2023", "[CLAIMED] lane x"),
            ("2026-09-08T01:00:00Z", "github-actions[bot]", "CI ok"),
        ],
        "prs": {12: {"numero": 12, "state": "closed", "merged_at": "2026-09-09T00:00:00Z", "titre": "pr"}},
    }
    t = trajectoire(issue, evts)
    verifie(t["reprises"] == 1, f"reprises (={t['reprises']})")
    verifie(t["inactivite_totale_h"] > 24, "inactivite totale")
    verifie(t["commentaires_bot"] == 1, "commentaires bot")
    verifie(t["commentaires_fond"] == 1, "commentaires fond")
    verifie(t["prs_merged"] == 1, "prs merged")
    verifie(t["marqueurs"]["CLAIMED"] == 1, "marqueur CLAIMED")
    verifie(t["couverture"]["delivered"] is False, "couverture delivered")

    for echec in echecs:
        print(f"ECHEC: {echec}")
    print(f"self-test: {len(echecs)} echec(s)")
    return 1 if echecs else 0


if __name__ == "__main__":
    sys.exit(main())
