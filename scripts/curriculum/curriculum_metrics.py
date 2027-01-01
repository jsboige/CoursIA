#!/usr/bin/env python3
"""Organe de mesure des rendus — M1 (taux de rendu) et M2 (decrochage).

Lit uniquement des metadonnees de PR (compte opaque, date de depot,
chemin du carnet, etat, filtre fork) et rend des agregats pre-enregistres
dans docs/curriculum/metriques-pre-enregistrees.md. Aucun nom, aucun
identifiant, aucun corps de PR ne sort : les identifiants de groupe sont
des cles opaques d'entree, jamais serialisees.

Regles porteuses :
- seuil de 3 groupes par sous-cellule publiee (section 1 du document) ;
- suppression complementaire : le total d'une ligne est publie (c'est la
  metrique) ; c'est donc la repartition par carnet qui cede. Si ce qui
  manque au total vaut 1 ou 2 groupes, ou exactement 2 par carnet omis,
  la plus petite valeur publiee est retiree a son tour. S'il n'y a plus
  rien a retirer, la ligne entiere est masquee. Le nom et le nombre des
  carnets omis ne sortent pas : avec eux, la soustraction redeviendrait
  possible ;
- M2 : fenetres censurees (les deux dernieres), k = 2, population ancree
  dans la fenetre de reference ;
- fenetres actives (v1.1) : semaines ou au moins 3 groupes du cours ont
  rendu ; les semaines civiles, semaines vides comprises, restent
  disponibles pour le controle negatif de l'issue #34547 ;
- seances sans exercice : marquees explicitement, exclues de M2 et des
  distributions par carnet.

Usage, sur des donnees deja reunies :
    python scripts/curriculum/curriculum_metrics.py --input fixture.json \
        --declared-groups 46 --windows active --version v1.1 \
        --format json|markdown

Usage, sur une cohorte close :
    python scripts/curriculum/curriculum_metrics.py --fetch jsboige/CoursIA \
        --cohorte cohorte.json --since 2026-03-01 --until 2026-07-31

Le fichier de cohorte associe chaque cours a ses depots, dont les forks
donnent le denominateur, et aux dossiers de carnets qui le designent :
    {"Cours A": {"depots": ["compte/depot-du-cours"],
                 "chemins": ["MyIA.AI.Notebooks/SymbolicAI/"]}}
Une seule entree avec les depots et les dossiers de plusieurs cours mesure
ces cours reunis.
"""

from __future__ import annotations

import argparse
import json
import subprocess
import sys
import time
from collections import defaultdict
from datetime import date, datetime, timedelta, timezone
from pathlib import Path
from typing import Any, Iterable, Mapping, Sequence

SEUIL_MIN_GROUPES = 3
K_DECOCHAGE = 2
FENETRES_CENSUREES = 2
PLAFOND_RECHERCHE = 1000  # l'API de recherche GitHub ne sert rien au-dela
ATTENTES_REPRISE = (2, 10, 30)  # secondes, apres une erreur passagere de GitHub


def _parse_date(value: str) -> datetime:
    """Parse une horodatage ISO 8601 (avec Z ou offset)."""
    return datetime.fromisoformat(value.replace("Z", "+00:00"))


def _semaine_iso(dt: datetime) -> tuple[int, int]:
    """Numero de semaine ISO (annee, semaine) de la date de depot."""
    iso = dt.astimezone(timezone.utc).isocalendar()
    return (iso[0], iso[1])


class Fenetre:
    """Une fenetre de mesure : etique, borne de debut incluse, fin exclue.

    `cours` vaut None pour une fenetre globale (semaines civiles) ou le
    nom du cours pour une fenetre active v1.1, propre a ce cours : une
    semaine active pour un cours ne s'applique pas aux autres.
    """

    def __init__(self, etiquette: str, debut: date, fin: date, cours: str | None = None) -> None:
        self.etiquette = etiquette
        self.debut = debut
        self.fin = fin
        self.cours = cours

    def contient(self, dt: datetime) -> bool:
        d = dt.astimezone(timezone.utc).date()
        return self.debut <= d < self.fin

    def __repr__(self) -> str:  # pragma: no cover - aide au debug
        return f"Fenetre({self.etiquette!r}, {self.debut}, {self.fin})"


def fenetres_civiles(dates: Iterable[datetime]) -> list[Fenetre]:
    """Toutes les semaines civiles ISO, de la premiere date a la derniere.

    Une semaine sans aucun rendu cree une fenetre comme les autres : c'est
    ce qui distingue les semaines civiles (v1.0) des semaines actives (v1.1).
    """
    semaines = [_semaine_iso(d) for d in dates]
    if not semaines:
        return []
    debut = date.fromisocalendar(*min(semaines), 1)
    dernier = date.fromisocalendar(*max(semaines), 1)
    fenetres: list[Fenetre] = []
    while debut <= dernier:
        fin = debut + timedelta(days=7)
        annee, semaine, _ = debut.isocalendar()
        # L'annee fait partie de l'etiquette : deux annees ne partagent
        # jamais la meme etiquette (S1 2025 et S1 2026 sont distinctes).
        fenetres.append(Fenetre(f"S{annee}-{semaine:02d}", debut, fin))
        debut = fin
    return fenetres


def fenetres_actives(
    enregistrements: Sequence[dict[str, Any]],
    seuil: int = SEUIL_MIN_GROUPES,
) -> list[Fenetre]:
    """v1.1 : semaines ou au moins `seuil` groupes distincts DU COURS ont rendu.

    La mesure porte sur la date de depot (created_at) et est calculee
    par cours : les groupes de cours differents ne se cumulent pas pour
    ouvrir une fenetre. Chaque cours renumerote ses propres semaines
    actives A1, A2, ... dans l'ordre chronologique, pour ne pas exposer
    le calendrier civil. La liste retournee trie par (debut, cours).
    """
    groupes_par_cle: dict[tuple[str, int, int], set[str]] = defaultdict(set)
    for rec in enregistrements:
        annee, semaine = _semaine_iso(_parse_date(rec["created_at"]))
        groupes_par_cle[(rec["course"], annee, semaine)].add(rec["group"])
    par_cours: dict[str, list[tuple[int, int]]] = defaultdict(list)
    for (cours, annee, semaine), groupes in groupes_par_cle.items():
        if len(groupes) >= seuil:
            par_cours[cours].append((annee, semaine))
    fenetres: list[Fenetre] = []
    for cours, semaines in par_cours.items():
        for i, (annee, semaine) in enumerate(sorted(semaines), start=1):
            debut = date.fromisocalendar(annee, semaine, 1)
            fenetres.append(Fenetre(f"A{i}", debut, debut + timedelta(days=7), cours=cours))
    fenetres.sort(key=lambda f: (f.debut, f.cours or ""))
    return fenetres


def _fenetre_de(dt: datetime, fenetres: Sequence[Fenetre], cours: str | None = None) -> Fenetre | None:
    for fenetre in fenetres:
        if fenetre.cours is not None and fenetre.cours != cours:
            continue
        if fenetre.contient(dt):
            return fenetre
    return None


def _publier_repartition(
    cellules: Mapping[str, int],
    total: int,
    seuil: int = SEUIL_MIN_GROUPES,
) -> dict[str, Any] | None:
    """Repartition par carnet, ou None quand la ligne entiere est masquee.

    `total` est publie sur la meme ligne. Un lecteur peut donc calculer le
    reste : total - somme des cellules publiees. Il sait aussi qu'un carnet
    omis vaut au plus `seuil` - 1 groupes. Deux restes le renseignent :
    - de 1 a `seuil` - 1 : c'est un effectif sous le seuil ;
    - `seuil` - 1 par carnet omis : ils sont tous a ce maximum.
    Dans les deux cas, la plus petite valeur publiee est omise elle aussi,
    avec tous les carnets qui ont cette valeur : en garder un dirait lequel
    a ete retire. Un seul retrait suffit, puisqu'il ajoute au moins `seuil`
    groupes au reste. Sans rien a retirer, la ligne est masquee.

    Pour M1, un groupe peut rendre plusieurs carnets : la somme peut
    depasser le total, et la soustraction ne dit alors rien.

    Seul un booleen signale une omission, jamais le nom ni le nombre des
    carnets omis.
    """
    if total < seuil:
        return None
    publiees = {k: v for k, v in sorted(cellules.items()) if v >= seuil}
    omis = len(cellules) - len(publiees)
    reste = total - sum(publiees.values())
    if omis and (0 < reste < seuil or reste == (seuil - 1) * omis):
        if not publiees:
            return None
        plus_petite = min(publiees.values())
        publiees = {k: v for k, v in publiees.items() if v != plus_petite}
    return {"cellules": publiees, "cellules_omises": len(publiees) < len(cellules)}


def _repartition_masquee() -> dict[str, Any]:
    """Ce que montre une ligne masquee, quelle qu'en soit la raison."""
    return {"cellules": {}, "cellules_omises": True}


def calculer_m1(
    enregistrements: Sequence[dict[str, Any]],
    fenetres: Sequence[Fenetre],
    groupes_declares: int | Mapping[str, int],
    version: str = "v1.1",
) -> list[dict[str, Any]]:
    """M1 : taux de rendu par fenetre, par carnet et par cours.

    Un groupe compte une fois par fenetre et par carnet (plusieurs PR
    vers le meme carnet dans la fenetre = un rendu). Le denominateur est
    le nombre de groupes declares (proxy forks, document section 3).
    Ce nombre est propre a chaque cours : un entier vaut pour tous, un
    dictionnaire donne un denominateur par cours.
    """
    rendus: dict[tuple[str, str, str], set[str]] = defaultdict(set)
    # (fenetre, cours, carnet) -> groupes
    for rec in enregistrements:
        fenetre = _fenetre_de(_parse_date(rec["created_at"]), fenetres, cours=rec["course"])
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
        # Meme regle que M2 (document sections 1 et 4) : sous 3 groupes
        # distincts, ou si le total trahit la repartition, la cellule
        # cours x fenetre n'est pas publiee.
        repartition = _publier_repartition(carnets, total=len(groupes_fenetre))
        publie = repartition is not None
        declares = groupes_declares.get(cours, 0) if isinstance(groupes_declares, Mapping) else groupes_declares
        lignes.append(
            {
                "metrique": "M1",
                "version": version,
                "fenetre": etiquette,
                "cours": cours,
                "numerateur": len(groupes_fenetre) if publie else None,
                "denominateur": declares if publie else None,
                "taux": round(len(groupes_fenetre) / declares, 4) if publie and declares else None,
                "masquee": not publie,
                "par_carnet": repartition or _repartition_masquee(),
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
    # Dernier carnet rendu par groupe et par cours : le carnet de date de
    # depot la plus recente, independamment de l'ordre de lecture des
    # enregistrements. A date egale, le chemin lexicographiquement le
    # plus grand gagne (regle deterministe, sans dependre du payload).
    dernier: dict[tuple[str, str], tuple[datetime, str]] = {}
    for rec in enregistrements:
        dt = _parse_date(rec["created_at"])
        fenetre = _fenetre_de(dt, fenetres, cours=rec["course"])
        if fenetre is None:
            continue
        cle = (fenetre.etiquette, rec["course"])
        rendus_par_fenetre[cle].add(rec["group"])
        candidat = (dt, rec["notebook"])
        if candidat > dernier.get((rec["group"], rec["course"]), (datetime.min.replace(tzinfo=timezone.utc), "")):
            dernier[(rec["group"], rec["course"])] = candidat
    dernier_carnet = {cle: carnet for cle, (_, carnet) in dernier.items()}

    # La censure et les fenetres suivantes se mesurent par cours : les
    # fenetres actives d'un cours ne comptent pas pour les autres. Les
    # fenetres globales (semaines civiles) sont mesurees une fois par
    # cours present dans les rendus.
    par_cle: dict[str | None, list[Fenetre]] = defaultdict(list)
    for fenetre in fenetres:
        par_cle[fenetre.cours].append(fenetre)
    sequences: list[tuple[str | None, list[Fenetre]]] = []
    for cle, sequence in par_cle.items():
        sequence.sort(key=lambda f: f.debut)
        if cle is not None:
            sequences.append((cle, sequence))
        else:
            for cours_nom in sorted({c for (_, c) in rendus_par_fenetre}):
                sequences.append((cours_nom, sequence))

    lignes: list[dict[str, Any]] = []
    for cours_nom, sequence in sequences:
        derniere_observable = len(sequence) - FENETRES_CENSUREES
        for i, fenetre in enumerate(sequence[:derniere_observable]):
            if (cours_nom, fenetre.etiquette) in sans_exercice:
                continue
            fenetres_suivantes = sequence[i + 1 : i + 1 + K_DECOCHAGE]
            if any((cours_nom, f.etiquette) in sans_exercice for f in fenetres_suivantes):
                continue
            ancre = rendus_par_fenetre[(fenetre.etiquette, cours_nom)]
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
            repartition = _publier_repartition(distribution, total=len(decrochages))
            publie = repartition is not None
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
                    "dernier_carnet_avant_decrochage": repartition or _repartition_masquee(),
                }
            )
    lignes.sort(key=lambda l: (l["cours"] or "", l["fenetre"]))
    return lignes


def calculer(
    enregistrements: Sequence[dict[str, Any]],
    fenetres: Sequence[Fenetre],
    groupes_declares: int | Mapping[str, int],
    version: str = "v1.1",
    seances_sans_exercice: Iterable[tuple[str, str]] | None = None,
) -> dict[str, Any]:
    """Rapport complet M1 + M2, sans aucun identifiant de groupe."""
    par_cle: dict[str | None, list[str]] = {}
    for fenetre in fenetres:
        par_cle.setdefault(fenetre.cours, []).append(fenetre.etiquette)
    return {
        "version": version,
        "groupes_declares": dict(groupes_declares) if isinstance(groupes_declares, Mapping) else groupes_declares,
        "fenetres": par_cle,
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


REQUETE_PR = """
query($q: String!, $apres: String) {
  search(query: $q, type: ISSUE, first: 50, after: $apres) {
    issueCount
    pageInfo { hasNextPage endCursor }
    nodes { ... on PullRequest {
      number createdAt mergedAt isCrossRepository
      author { login }
      files(first: 100) { nodes { path } }
    } }
  }
}"""

REQUETE_FORKS = """
query($proprio: String!, $nom: String!, $apres: String) {
  repository(owner: $proprio, name: $nom) {
    forks(first: 100, after: $apres) {
      pageInfo { hasNextPage endCursor }
      nodes { owner { login } }
    }
  }
}"""


def _graphql(requete: str, **variables: str | None) -> dict[str, Any]:
    """Une requete GraphQL. Le corps des PR n'est jamais demande."""
    args = ["gh", "api", "graphql", "-f", f"query={requete}"]
    for nom, valeur in variables.items():
        if valeur is not None:
            args += ["-f", f"{nom}={valeur}"]
    for attente in (*ATTENTES_REPRISE, None):
        resultat = subprocess.run(args, capture_output=True, text=True, encoding="utf-8")
        if resultat.returncode == 0:
            return json.loads(resultat.stdout)["data"]
        if attente is not None:
            time.sleep(attente)
    raise RuntimeError(f"lecture GitHub impossible : {resultat.stderr.strip()[:200]}")


def recuperer_prs(depot: str, depuis: date, jusque: date) -> list[dict[str, Any]]:
    """PR ouvertes depuis un fork entre deux dates incluses, une entree par PR.

    La recherche GitHub ne sert que les 1000 premiers resultats. Une periode
    qui en compte davantage est coupee en deux, et une journee qui depasse
    seule ce plafond arrete la lecture : un releve incomplet ne se rend pas
    en silence.
    """
    q = f"repo:{depot} is:pr created:{depuis}..{jusque} sort:created-asc"
    prs: list[dict[str, Any]] = []
    apres: str | None = None
    while True:
        page = _graphql(REQUETE_PR, q=q, apres=apres)["search"]
        if page["issueCount"] > PLAFOND_RECHERCHE:
            if depuis == jusque:
                raise RuntimeError(
                    f"{page['issueCount']} PR le {depuis} : au-dela du plafond de l'API de recherche"
                )
            milieu = depuis + (jusque - depuis) // 2
            return recuperer_prs(depot, depuis, milieu) + recuperer_prs(
                depot, milieu + timedelta(days=1), jusque
            )
        for pr in page["nodes"]:
            if not pr["isCrossRepository"] or not pr["author"]:
                continue
            chemins = [f["path"] for f in pr["files"]["nodes"]]
            prs.append(
                {
                    "group": pr["author"]["login"],
                    "created_at": pr["createdAt"],
                    "state": "merged" if pr["mergedAt"] else "open",
                    "carnets": [c for c in chemins if c.endswith(".ipynb")],
                }
            )
        if not page["pageInfo"]["hasNextPage"]:
            return prs
        apres = page["pageInfo"]["endCursor"]


def recuperer_forks(depot: str) -> set[str]:
    """Comptes ayant un fork du depot d'un cours (groupes declares, section 3)."""
    proprio, nom = depot.split("/")
    comptes: set[str] = set()
    apres: str | None = None
    while True:
        forks = _graphql(REQUETE_FORKS, proprio=proprio, nom=nom, apres=apres)["repository"]["forks"]
        comptes |= {n["owner"]["login"] for n in forks["nodes"]}
        if not forks["pageInfo"]["hasNextPage"]:
            return comptes
        apres = forks["pageInfo"]["endCursor"]


def rattacher(
    prs: Sequence[dict[str, Any]],
    cohorte: Mapping[str, Mapping[str, Any]],
    forks: Mapping[str, set[str]],
) -> list[dict[str, Any]]:
    """Un enregistrement par carnet rendu, rattache a son cours par le chemin.

    Un compte peut avoir un fork de plusieurs cours : c'est le dossier du
    carnet qui designe le cours. Un compte sans fork du cours n'y compte
    pas (section 3, M1), sinon le numerateur sortirait du denominateur.
    """
    enregistrements: list[dict[str, Any]] = []
    for pr in prs:
        for carnet in pr["carnets"]:
            for cours, regle in cohorte.items():
                if pr["group"] in forks[cours] and carnet.startswith(tuple(regle["chemins"])):
                    enregistrements.append(
                        {
                            "group": pr["group"],
                            "course": cours,
                            "notebook": carnet,
                            "created_at": pr["created_at"],
                            "state": pr["state"],
                        }
                    )
    return enregistrements


def resumer_cohorte(prs: Sequence[dict[str, Any]], forks: Mapping[str, set[str]]) -> dict[str, int | None]:
    """Vue d'ensemble de la cohorte, tous cours confondus, sous le meme seuil."""
    comptes = set().union(*forks.values())
    siennes = [pr for pr in prs if pr["group"] in comptes]
    if len({pr["group"] for pr in siennes}) < SEUIL_MIN_GROUPES:
        return {"comptes_avec_fork": None, "comptes_avec_pr": None, "pr": None, "pr_un_seul_carnet": None}
    return {
        "comptes_avec_fork": len(comptes),
        "comptes_avec_pr": len({pr["group"] for pr in siennes}),
        "pr": len(siennes),
        "pr_un_seul_carnet": sum(len(pr["carnets"]) == 1 for pr in siennes),
    }


def main(argv: Sequence[str] | None = None) -> int:
    parseur = argparse.ArgumentParser(description="Organe de mesure M1/M2 (pre-enregistre).")
    parseur.add_argument("--input", type=Path, help="Fixture JSON (enregistrements + parametres).")
    parseur.add_argument("--fetch", metavar="DEPOT", help="Recuperer les metadonnees de PR via gh api.")
    parseur.add_argument("--cohorte", type=Path, help="Cours, depots et dossiers (JSON, avec --fetch).")
    parseur.add_argument("--since", type=date.fromisoformat, help="Premier jour lu (avec --fetch).")
    parseur.add_argument("--until", type=date.fromisoformat, help="Dernier jour lu (avec --fetch).")
    parseur.add_argument("--declared-groups", type=int, help="Groupes declares (denominateur M1).")
    parseur.add_argument("--windows", choices=["active", "civil"], default="active")
    parseur.add_argument("--version", default="v1.1")
    parseur.add_argument("--format", choices=["json", "markdown"], default="json")
    args = parseur.parse_args(argv)

    groupes_declares: int | dict[str, int]
    resume: dict[str, int | None] | None = None
    if args.input:
        donnees = charger_fixture(args.input)
        enregistrements = donnees["enregistrements"]
        groupes_declares = args.declared_groups or donnees.get("groupes_declares", 0)
        seances = [tuple(x) for x in donnees.get("seances_sans_exercice", [])]
    elif args.fetch:
        if not (args.cohorte and args.since and args.until):
            parseur.error("--fetch demande --cohorte, --since et --until")
        cohorte = json.loads(args.cohorte.read_text(encoding="utf-8"))
        forks = {
            cours: set().union(*map(recuperer_forks, regle["depots"]))
            for cours, regle in cohorte.items()
        }
        prs = recuperer_prs(args.fetch, args.since, args.until)
        enregistrements = rattacher(prs, cohorte, forks)
        groupes_declares = {cours: len(comptes) for cours, comptes in forks.items()}
        resume = resumer_cohorte(prs, forks)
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
    if resume is not None:
        rapport["cohorte"] = resume
    if args.format == "markdown":
        sys.stdout.write(rendre_markdown(rapport))
    else:
        sys.stdout.write(json.dumps(rapport, indent=2, ensure_ascii=False) + "\n")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
