#!/usr/bin/env python3
"""Organe de mesure des rendus — M1 (taux de rendu) et M2 (decrochage).

Lit uniquement des metadonnees de PR (compte opaque, date de depot,
chemin du carnet, etat, filtre fork) et rend des agregats pre-enregistres
dans docs/curriculum/metriques-pre-enregistrees.md. Aucun nom, aucun
identifiant, aucun corps de PR ne sort : les identifiants de groupe sont
des cles opaques d'entree, jamais serialisees.

Regles porteuses :
- seuil de 3 groupes par sous-cellule publiee (section 1 du document) ;
- suppression complementaire : si une seule cellule d'une partition est
  sous le seuil, le total de la partition n'est pas publie, sinon la
  cellule masquee se reconstitue par difference ;
- M2 : fenetres censurees (les deux dernieres), k = 2, population ancree
  dans la fenetre de reference ;
- fenetres actives (v1.1) : semaines ou au moins 3 groupes du cours ont
  rendu ; les semaines civiles restent disponibles pour le controle
  negatif de l'issue #34547 ;
- seances sans exercice : marquees explicitement, exclues de M2 et des
  distributions par carnet.

Usage :
    python scripts/curriculum/curriculum_metrics.py --input fixture.json \
        --declared-groups 46 --windows active --version v1.1 \
        --format json|markdown
"""

from __future__ import annotations

import argparse
import json
import subprocess
import sys
from collections import defaultdict
from datetime import date, datetime, timedelta, timezone
from pathlib import Path
from typing import Any, Iterable, Sequence

SEUIL_MIN_GROUPES = 3
K_DECOCHAGE = 2
FENETRES_CENSUREES = 2


def _parse_date(value: str) -> datetime:
    """Parse une horodatage ISO 8601 (avec Z ou offset)."""
    return datetime.fromisoformat(value.replace("Z", "+00:00"))


def _semaine_iso(dt: datetime) -> tuple[int, int]:
    """Numero de semaine ISO (annee, semaine) de la date de depot."""
    iso = dt.astimezone(timezone.utc).isocalendar()
    return (iso[0], iso[1])


class Fenetre:
    """Une fenetre de mesure : etique, borne de debut incluse, fin exclue."""

    def __init__(self, etiquette: str, debut: date, fin: date) -> None:
        self.etiquette = etiquette
        self.debut = debut
        self.fin = fin

    def contient(self, dt: datetime) -> bool:
        d = dt.astimezone(timezone.utc).date()
        return self.debut <= d < self.fin

    def __repr__(self) -> str:  # pragma: no cover - aide au debug
        return f"Fenetre({self.etiquette!r}, {self.debut}, {self.fin})"


def fenetres_civiles(dates: Iterable[datetime]) -> list[Fenetre]:
    """Semaines civiles ISO couvertes par les dates (controle negatif)."""
    semaines = sorted({_semaine_iso(d) for d in dates})
    fenetres: list[Fenetre] = []
    for annee, semaine in semaines:
        debut = date.fromisocalendar(annee, semaine, 1)
        fenetres.append(Fenetre(f"S{semaine}", debut, debut + timedelta(days=7)))
    return fenetres


def fenetres_actives(
    enregistrements: Sequence[dict[str, Any]],
    seuil: int = SEUIL_MIN_GROUPES,
) -> list[Fenetre]:
    """v1.1 : semaines ou au moins `seuil` groupes distincts ont rendu.

    La mesure porte sur la date de depot (created_at). Les semaines
    actives sont triees chronologiquement et renumerotees A1, A2, ...
    dans l'ordre, pour ne pas exposer le calendrier civil.
    """
    groupes_par_semaine: dict[tuple[int, int], set[str]] = defaultdict(set)
    for rec in enregistrements:
        groupes_par_semaine[_semaine_iso(_parse_date(rec["created_at"]))].add(rec["group"])
    actives = sorted(s for s, g in groupes_par_semaine.items() if len(g) >= seuil)
    fenetres: list[Fenetre] = []
    for i, (annee, semaine) in enumerate(actives, start=1):
        debut = date.fromisocalendar(annee, semaine, 1)
        fenetres.append(Fenetre(f"A{i}", debut, debut + timedelta(days=7)))
    return fenetres


def _fenetre_de(dt: datetime, fenetres: Sequence[Fenetre]) -> Fenetre | None:
    for fenetre in fenetres:
        if fenetre.contient(dt):
            return fenetre
    return None


def _publier_partition(
    cellules: dict[str, int],
    total: int | None,
    seuil: int = SEUIL_MIN_GROUPES,
) -> dict[str, Any]:
    """Publie une partition de comptes avec seuil et suppression complementaire.

    Une cellule est publiee si son compte atteint le seuil. Si exactement
    une cellule est masquee, le total est masque aussi : sinon la cellule
    masquee se reconstitue par difference avec le total publie.
    """
    publiees = {k: v for k, v in sorted(cellules.items()) if v >= seuil}
    masquees = sorted(k for k, v in cellules.items() if v < seuil)
    total_publie = total if (total is not None and len(masquees) != 1) else None
    return {"cellules": publiees, "masquees": masquees, "total": total_publie}


def calculer_m1(
    enregistrements: Sequence[dict[str, Any]],
    fenetres: Sequence[Fenetre],
    groupes_declares: int,
    version: str = "v1.1",
) -> list[dict[str, Any]]:
    """M1 : taux de rendu par fenetre, par carnet et par cours.

    Un groupe compte une fois par fenetre et par carnet (plusieurs PR
    vers le meme carnet dans la fenetre = un rendu). Le denominateur est
    le nombre de groupes declares (proxy forks, document section 3).
    La distribution par carnet est une partition par (fenetre, cours) :
    le total y est le nombre de groupes distincts ayant rendu dans la
    fenetre pour ce cours.
    """
    rendus: dict[tuple[str, str, str], set[str]] = defaultdict(set)
    # (fenetre, cours, carnet) -> groupes
    for rec in enregistrements:
        fenetre = _fenetre_de(_parse_date(rec["created_at"]), fenetres)
        if fenetre is None:
            continue
        rendus[(fenetre.etiquette, rec["course"], rec["notebook"])].add(rec["group"])

    lignes: list[dict[str, Any]] = []
    couples = sorted({(et, cours) for (et, cours, _) in rendus})
    for etiquette, cours in couples:
        carnets = {
            carnet: len(groupes)
            for (et, c, carnet), groupes in rendus.items()
            if et == etiquette and c == cours
        }
        groupes_fenetre = {
            g for (et, c, _), groupes in rendus.items() if et == etiquette and c == cours for g in groupes
        }
        partition = _publier_partition(carnets, total=len(groupes_fenetre))
        lignes.append(
            {
                "metrique": "M1",
                "version": version,
                "fenetre": etiquette,
                "cours": cours,
                "numerateur": len(groupes_fenetre),
                "denominateur": groupes_declares,
                "taux": round(len(groupes_fenetre) / groupes_declares, 4) if groupes_declares else None,
                "par_carnet": partition,
            }
        )
    return lignes


def calculer_m2(
    enregistrements: Sequence[dict[str, Any]],
    fenetres: Sequence[Fenetre],
    version: str = "v1.1",
    seances_sans_exercice: Iterable[tuple[str, str]] | None = None,
) -> list[dict[str, Any]]:
    """M2 : decrochage (k = 2) par fenetre de reference, population ancree.

    Les deux dernieres fenetres sont censurees. Une fenetre marquee
    (cours, fenetre) dans `seances_sans_exercice` n'est pas une absence :
    elle est exclue des deux fenetres suivantes de la mesure.
    """
    sans_exercice = set(seances_sans_exercice or [])
    rendus_par_fenetre: dict[tuple[str, str], set[str]] = defaultdict(set)
    dernier_carnet: dict[tuple[str, str], str] = {}
    for rec in enregistrements:
        fenetre = _fenetre_de(_parse_date(rec["created_at"]), fenetres)
        if fenetre is None:
            continue
        cle = (fenetre.etiquette, rec["course"])
        rendus_par_fenetre[cle].add(rec["group"])
        dernier_carnet[(rec["group"], rec["course"])] = rec["notebook"]

    lignes: list[dict[str, Any]] = []
    derniere_observable = len(fenetres) - FENETRES_CENSUREES
    for i, fenetre in enumerate(fenetres[:derniere_observable]):
        fenetres_suivantes = fenetres[i + 1 : i + 1 + K_DECOCHAGE]
        cours = sorted({c for (et, c) in rendus_par_fenetre if et == fenetre.etiquette})
        for cours_nom in cours:
            if (cours_nom, fenetre.etiquette) in sans_exercice:
                continue
            ancre = rendus_par_fenetre[(fenetre.etiquette, cours_nom)]
            if any(
                (cours_nom, f.etiquette) in sans_exercice for f in fenetres_suivantes
            ):
                continue
            decrochages = [
                g
                for g in ancre
                if all(
                    g not in rendus_par_fenetre[(f.etiquette, cours_nom)]
                    for f in fenetres_suivantes
                )
            ]
            distribution = defaultdict(int)
            for g in decrochages:
                distribution[dernier_carnet.get((g, cours_nom), "?")] += 1
            partition = _publier_partition(dict(distribution), total=len(decrochages))
            publie = len(decrochages) >= SEUIL_MIN_GROUPES
            lignes.append(
                {
                    "metrique": "M2",
                    "version": version,
                    "fenetre": fenetre.etiquette,
                    "cours": cours_nom,
                    "numerateur": len(decrochages) if publie else None,
                    "denominateur": len(ancre) if publie else None,
                    "taux": round(len(decrochages) / len(ancre), 4) if publie and ancre else None,
                    "masquee": not publie,
                    "dernier_carnet_avant_decrochage": partition,
                }
            )
    return lignes


def calculer(
    enregistrements: Sequence[dict[str, Any]],
    fenetres: Sequence[Fenetre],
    groupes_declares: int,
    version: str = "v1.1",
    seances_sans_exercice: Iterable[tuple[str, str]] | None = None,
) -> dict[str, Any]:
    """Rapport complet M1 + M2, sans aucun identifiant de groupe."""
    return {
        "version": version,
        "groupes_declares": groupes_declares,
        "fenetres": [f.etiquette for f in fenetres],
        "M1": calculer_m1(enregistrements, fenetres, groupes_declares, version),
        "M2": calculer_m2(enregistrements, fenetres, version, seances_sans_exercice),
    }


def rendre_markdown(rapport: dict[str, Any]) -> str:
    """Tableau markdown du rapport, memes champs que le JSON."""
    lignes = ["| Metrique | Version | Fenetre | Cours | Numerateur | Denominateur | Taux |", "| --- | --- | --- | --- | --- | --- | --- |"]
    for metrique in ("M1", "M2"):
        for ligne in rapport[metrique]:
            if ligne.get("numerateur") is None:
                continue
            lignes.append(
                f"| {metrique} | {ligne['version']} | {ligne['fenetre']} | {ligne['cours']} "
                f"| {ligne['numerateur']} | {ligne['denominateur']} | {ligne['taux']} |"
            )
    return "\n".join(lignes) + "\n"


def charger_fixture(chemin: Path) -> dict[str, Any]:
    """Charge un fichier JSON de fixture : enregistrements + parametres."""
    donnees = json.loads(chemin.read_text(encoding="utf-8"))
    return donnees


def _exec_gh(args: list[str]) -> dict[str, Any]:
    """Appelle `gh api` et retourne le JSON ; jamais de corps de PR lu."""
    resultat = subprocess.run(
        ["gh", "api", *args],
        check=True,
        capture_output=True,
        text=True,
        encoding="utf-8",
    )
    return json.loads(resultat.stdout)


def recuperer_prs(depot: str, limite: int = 500) -> list[dict[str, Any]]:
    """Recupere les metadonnees de PR par pagination search/issues.

    Filtre `head.repo.fork == true` (document section 2, point 3) et ne
    lit que les metadonnees : jamais le corps des PR ni des issues.
    """
    enregistrements: list[dict[str, Any]] = []
    page = 1
    while len(enregistrements) < limite:
        # Parametres GET dans l'URL : `-F` basculerait la requete en POST.
        try:
            donnees = _exec_gh(
                [
                    f"search/issues?q=repo:{depot}+type:pr"
                    f"&per_page=100&page={page}&sort=created&order=asc"
                ]
            )
        except subprocess.CalledProcessError:
            # L'API de recherche ne sert que les 1000 premiers resultats :
            # on garde ce qui a ete collecte (les cohortes sont bien en
            # dessous de ce plafond).
            break
        items = donnees.get("items", [])
        if not items:
            break
        for item in items:
            # `head` est null dans les resultats de recherche : le filtre
            # fork passe par le detail de la PR (metadonnees seulement).
            detail = _exec_gh([f"repos/{depot}/pulls/{item['number']}"])
            head = detail.get("head") or {}
            if not (head.get("repo") or {}).get("fork"):
                continue
            fichiers = _exec_gh([f"repos/{depot}/pulls/{item['number']}/files?per_page=100"])
            carnets = [f["filename"] for f in fichiers if f["filename"].endswith(".ipynb")]
            for carnet in carnets:
                enregistrements.append(
                    {
                        "group": item["user"]["login"],
                        "course": depot,
                        "notebook": carnet,
                        "created_at": item["created_at"],
                        "state": "merged" if item.get("merged_at") else "open",
                    }
                )
        page += 1
    return enregistrements


def main(argv: Sequence[str] | None = None) -> int:
    parseur = argparse.ArgumentParser(description="Organe de mesure M1/M2 (pre-enregistre).")
    parseur.add_argument("--input", type=Path, help="Fixture JSON (enregistrements + parametres).")
    parseur.add_argument("--fetch", metavar="DEPOT", help="Recuperer les metadonnees de PR via gh api.")
    parseur.add_argument("--declared-groups", type=int, help="Groupes declares (denominateur M1).")
    parseur.add_argument("--windows", choices=["active", "civil"], default="active")
    parseur.add_argument("--version", default="v1.1")
    parseur.add_argument("--format", choices=["json", "markdown"], default="json")
    args = parseur.parse_args(argv)

    if args.input:
        donnees = charger_fixture(args.input)
        enregistrements = donnees["enregistrements"]
        groupes_declares = args.declared_groups or donnees.get("groupes_declares", 0)
        seances = [tuple(x) for x in donnees.get("seances_sans_exercice", [])]
    elif args.fetch:
        enregistrements = recuperer_prs(args.fetch)
        groupes_declares = args.declared_groups or 0
        seances = []
    else:
        parseur.error("fournir --input ou --fetch")

    if args.windows == "active":
        fenetres = fenetres_actives(enregistrements)
    else:
        fenetres = fenetres_civiles(
            _parse_date(r["created_at"]) for r in enregistrements
        )

    rapport = calculer(enregistrements, fenetres, groupes_declares, args.version, seances)
    if args.format == "markdown":
        sys.stdout.write(rendre_markdown(rapport))
    else:
        sys.stdout.write(json.dumps(rapport, indent=2, ensure_ascii=False) + "\n")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
