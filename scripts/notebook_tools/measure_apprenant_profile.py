"""Mesure du profil d'apprenant d'une serie de carnets (EPIC #31402, fille 2).

Le profil d'apprenant est **ecrit et versionne** (document de profil de la
serie) ; cet organe ne l'invente pas : il mesure ce que la serie fait
reellement, pour que le profil soit compare a des chiffres et non a des
souhaits.

Mesures par etape (groupe de carnets numerotes) :

- ``carnets`` : nombre de carnets de l'etape (tous jumeaux confondus) ;
- ``carnets_python`` : nombre de carnets du cote Python (le parcours de
  l'apprenant) ;
- ``cellules_code`` : nombre de cellules de code de l'etape ;
- ``plus_longue_serie_code`` : plus longue suite **consecutive** de cellules de
  code sans cellule d'interpretation entre deux -- c'est la mesure directe du
  « ressources de concentration » (la longueur d'une suite de cellules sans
  explication au-dela de laquelle l'apprenant decroche) ;
- ``prerequis_declares`` : nombre de carnets dont l'en-tete declare un socle
  (une mention « Prerequis » ou « Socle ») ;
- ``navigation`` : nombre de carnets dont l'en-tete porte une ligne de
  navigation (« Navigation », « Suivant » ou « Precedent ») munie d'un lien.

L'**en-tete** d'un carnet est l'ensemble des cellules markdown qui precedent la
premiere cellule de code -- pas la seule premiere cellule : beaucoup de carnets
separent le titre, les objectifs et les prerequis. Si le carnet s'ouvre sur du
code (cellule de parametres, import), l'en-tete est le premier bloc markdown
qui suit.

Mesures globales :

- ``max_cellules_code_carnet`` : le carnet le plus long (une seance) ;
- ``max_serie_code`` : la plus longue suite de code sans interpretation ;
- ``max_duree_declaree`` : la plus longue duree de seance declaree (en minutes ;
  la borne haute d'un intervalle fait foi) ;
- ``declarations`` : carnets declarant un prerequis, une duree, des objectifs ;
- ``etapes_sans_prerequis`` : les etapes dont aucun carnet ne declare de socle.

Le regroupement par etape se fait sur la **famille** et le numero portes par le
nom de fichier (``GameTheory-07-...`` -> ``GameTheory-07`` ; les sous-etapes
``07b`` sont comptees a part ; ``Coalitions-07-...`` est une autre etape). Un nom
qui ne suit pas cette forme tombe dans la famille ``(sans famille)``, avec le
numero qu'il porte ou ``(sans numero)``.

Usage :

    python scripts/notebook_tools/measure_apprenant_profile.py \\
        --series MyIA.AI.Notebooks/GameTheory [--json] [--profile <fichier>]

``--profile`` compare les mesures aux plafonds declares dans le document de
profil (lignes ``cle = valeur``) et signale les depassements.

Codes de sortie :

- ``0`` : tout a ete mesure, aucun plafond declare n'est depasse ;
- ``1`` : au moins un plafond est depasse (constat certain, meme si une partie
  de la serie n'a pas pu etre lue) ;
- ``2`` : mesure non concluante -- un carnet illisible, un plafond mesurable
  absent du profil ou dont la valeur n'est pas un nombre fini, un plafond de
  duree sans aucune duree declaree a lui comparer, une serie sans carnet ou un
  chemin introuvable. « Je n'ai pas pu mesurer » n'est jamais rendu comme
  « aucun depassement ».
"""

from __future__ import annotations

import argparse
import json
import math
import re
from pathlib import Path

#: Suffixes des carnets jumeaux (le parcours de l'apprenant est le cote Python).
GEMELOTS = ("-CSharp", "-Rust", "-Lean")

#: Motifs qui marquent une declaration de socle dans l'en-tete.
MOTIF_PREREQUIS = re.compile(r"pr[ée]requis|socle", re.IGNORECASE)

#: Ligne de navigation : elle nomme la navigation **et** porte un lien markdown.
MOTIF_NAVIGATION = re.compile(
    r"^(?=.*\]\()(?=.*(?:navigation|suivant|pr[ée]c[ée]dent))", re.IGNORECASE | re.MULTILINE
)

#: Objectifs d'apprentissage : un intitule en tete de ligne (« ### Objectifs »,
#: « **Objectif** : ») ou « L'objectif est de ... ». Une fonction objectif citee
#: dans une phrase n'en est pas un.
MOTIF_OBJECTIFS = re.compile(
    r"^\W*(?:\d+\W+)?objectifs?\b|\bobjectif(?: p[ée]dagogique)? est de\b",
    re.IGNORECASE | re.MULTILINE,
)

#: Un laps de temps : « 45 min », « 1 h », « 1 h 30 », « 1,5 h », ou « 45 » seul.
_LAPS = (
    r"(?P<{0}_nombre>\d+(?:[.,]\d+)?)"
    r"(?:\s*(?P<{0}_heure>h(?:eures?)?)(?![a-z])(?:\s*(?P<{0}_reste>[0-5]\d)(?!\d))?"
    r"|\s*(?P<{0}_minute>min(?:ute)?s?|mn)(?![a-z]))?"
)

#: Duree de seance declaree : un intitule court (« Duree estimee : »), un laps
#: de temps, et la borne haute s'il s'agit d'un intervalle (« 60-90 minutes »).
MOTIF_DUREE = re.compile(
    r"dur[ée]e\b[^0-9\n]{0,30}?"
    + _LAPS.format("bas")
    + r"(?:\s*(?:[-\u2013\u2014]|\bà\b|\ba\b)\s*"
    + _LAPS.format("haut")
    + r")?",
    re.IGNORECASE,
)

#: Numero d'etape porte par le nom (``GameTheory-07b-...`` -> etape ``07b``).
MOTIF_ETAPE = re.compile(r"(\d+)([a-z]?)-")

#: Famille et numero d'etape (``GameTheory-07b-...`` -> ``GameTheory`` / ``07b``).
#: La famille est le premier jeton du nom : sans elle, ``Coalitions-01-...``
#: et ``GameTheory-01-...`` atterrissent dans la meme etape.
MOTIF_FAMILLE_ETAPE = re.compile(r"^([A-Za-z][A-Za-z0-9]*)-(\d+)([a-z]?)(?:-|$)")

#: Cles de plafond acceptees dans le document de profil.
PLAFONDS = (
    "cellules_code_par_carnet",
    "plus_longue_serie_code",
    "duree_seance_max",
    "notions_neuves_par_etape",
)

#: Plafonds que l'organe sait comparer a une mesure (cle du profil -> mesure).
#: ``notions_neuves_par_etape`` n'y est pas : il se verifie a la lecture.
MESURABLES = {
    "cellules_code_par_carnet": "max_cellules_code_carnet",
    "plus_longue_serie_code": "max_serie_code",
    "duree_seance_max": "max_duree_declaree",
}

#: Codes de sortie du point d'entree.
CONFORME = 0
DEPASSEMENT = 1
NON_CONCLUANT = 2


class CarnetIllisible(ValueError):
    """Un carnet present sur disque dont les cellules ne peuvent pas etre lues."""


def _est_gemellot(nom: str) -> bool:
    """Vrai si le nom du carnet (sans extension) est un jumeau (C#, Rust, Lean)."""
    return nom.endswith(GEMELOTS)


def _numero_etape(nom: str) -> str:
    """Numero d'etape d'un carnet (``GameTheory-07b-...`` -> ``07b``)."""
    trouve = MOTIF_ETAPE.search(nom)
    if trouve is None:
        return "(sans numero)"
    return trouve.group(1) + trouve.group(2)


def _famille_etape(nom: str) -> tuple[str, str]:
    """Famille et numero d'etape d'un carnet (``GameTheory-07b-...``).

    La famille est le premier jeton du nom : elle separe les sous-series
    (``Coalitions-01-...``) du parcours principal (``GameTheory-01-...``),
    qui portent pourtant le meme numero d'etape.
    """
    trouve = MOTIF_FAMILLE_ETAPE.match(nom)
    if trouve is None:
        return ("(sans famille)", _numero_etape(nom))
    return (trouve.group(1), trouve.group(2) + trouve.group(3))


def _cellules(notebook: Path) -> list[dict]:
    """Retourne les cellules d'un carnet, dans l'ordre d'origine.

    Leve ``CarnetIllisible`` plutot que de rendre une liste vide : un carnet
    illisible compte comme zero cellule passerait sous tous les plafonds.
    """
    try:
        donnees = json.loads(notebook.read_text(encoding="utf-8"))
    except (OSError, ValueError) as erreur:  # JSON ou encodage invalide
        raise CarnetIllisible(f"{type(erreur).__name__}: {erreur}") from erreur
    cellules = donnees.get("cells") if isinstance(donnees, dict) else None
    if not isinstance(cellules, list) or not all(isinstance(c, dict) for c in cellules):
        raise CarnetIllisible("aucune liste de cellules (cle ``cells``)")
    return cellules


def _texte(cellule: dict) -> str:
    """Source texte d'une cellule (liste de chaines ou chaine)."""
    source = cellule.get("source", "")
    if isinstance(source, list):
        return "".join(str(part) for part in source)
    return str(source)


def _plus_longue_serie_code(cellules: list[dict]) -> int:
    """Plus longue suite consecutive de cellules de code sans interpretation."""
    meilleure = 0
    courante = 0
    for cellule in cellules:
        if cellule.get("cell_type") == "code":
            courante += 1
            meilleure = max(meilleure, courante)
        else:
            courante = 0
    return meilleure


def _entete(cellules: list[dict]) -> str:
    """Texte des cellules markdown placees avant la premiere cellule de code.

    Un carnet qui s'ouvre sur du code (parametres, import) a pour en-tete le
    premier bloc markdown qui suit.
    """
    textes: list[str] = []
    for cellule in cellules:
        if cellule.get("cell_type") == "code" and textes:
            break
        if cellule.get("cell_type") == "markdown":
            textes.append(_texte(cellule))
    return "\n\n".join(textes)


def _en_minutes(trouve: re.Match[str], borne: str) -> int | None:
    """Minutes d'une borne (``bas`` ou ``haut``) lue par ``MOTIF_DUREE``."""
    nombre = trouve.group(f"{borne}_nombre")
    if nombre is None:
        return None
    valeur = float(nombre.replace(",", "."))
    if trouve.group(f"{borne}_heure"):
        valeur = valeur * 60 + int(trouve.group(f"{borne}_reste") or 0)
    return round(valeur)


def _duree_declaree(texte: str) -> int | None:
    """Duree de seance declaree, en minutes (borne haute), ou ``None``."""
    trouve = MOTIF_DUREE.search(texte)
    if trouve is None:
        return None
    bas = _en_minutes(trouve, "bas")
    haut = _en_minutes(trouve, "haut")
    # « 45 min - 3 exercices » : un second nombre sans unite n'est pas une borne.
    if haut is None or (
        (trouve.group("bas_heure") or trouve.group("bas_minute"))
        and not (trouve.group("haut_heure") or trouve.group("haut_minute"))
    ):
        return bas
    return max(bas, haut)


def _mesure_carnet(notebook: Path) -> dict:
    """Mesures d'un carnet seul."""
    cellules = _cellules(notebook)
    entete = _entete(cellules)
    return {
        "chemin": notebook.as_posix(),
        "cellules_code": sum(1 for c in cellules if c.get("cell_type") == "code"),
        "plus_longue_serie_code": _plus_longue_serie_code(cellules),
        "prerequis_declares": bool(MOTIF_PREREQUIS.search(entete)),
        "objectifs": bool(MOTIF_OBJECTIFS.search(entete)),
        "navigation": bool(MOTIF_NAVIGATION.search(entete)),
        "duree_declaree": _duree_declaree(entete),
    }


def mesurer(serie: Path) -> dict:
    """Mesures de toute la serie, groupees par etape."""
    etapes: dict[str, dict] = {}
    carnets = sorted(p for p in serie.rglob("*.ipynb") if ".ipynb_checkpoints" not in p.parts)
    max_code = 0
    max_code_carnets: list[str] = []
    max_suite = 0
    max_suite_carnets: list[str] = []
    durees: list[tuple[int, str]] = []
    illisibles: list[dict] = []
    declarations = {"prerequis": 0, "duree": 0, "objectifs": 0, "navigation": 0}
    for carnet in carnets:
        try:
            mesure = _mesure_carnet(carnet)
        except CarnetIllisible as erreur:
            illisibles.append({"chemin": carnet.as_posix(), "raison": str(erreur)})
            continue
        famille, numero = _famille_etape(carnet.name)
        cle = f"{famille}-{numero}"
        etape = etapes.setdefault(
            cle,
            {
                "famille": famille,
                "etape": numero,
                "cle": cle,
                "carnets": 0,
                "carnets_python": 0,
                "cellules_code": 0,
                "plus_longue_serie_code": 0,
                "prerequis_declares": 0,
                "navigation": 0,
                "titres": [],
            },
        )
        etape["carnets"] += 1
        if not _est_gemellot(carnet.stem):
            etape["carnets_python"] += 1
        etape["cellules_code"] += mesure["cellules_code"]
        etape["plus_longue_serie_code"] = max(
            etape["plus_longue_serie_code"], mesure["plus_longue_serie_code"]
        )
        etape["prerequis_declares"] += 1 if mesure["prerequis_declares"] else 0
        etape["navigation"] += 1 if mesure["navigation"] else 0
        etape["titres"].append(carnet.stem)
        declarations["prerequis"] += 1 if mesure["prerequis_declares"] else 0
        declarations["navigation"] += 1 if mesure["navigation"] else 0
        if mesure["duree_declaree"] is not None:
            declarations["duree"] += 1
            durees.append((mesure["duree_declaree"], carnet.stem))
        declarations["objectifs"] += 1 if mesure["objectifs"] else 0
        if mesure["cellules_code"] > max_code:
            max_code = mesure["cellules_code"]
            max_code_carnets = [carnet.stem]
        elif mesure["cellules_code"] == max_code:
            max_code_carnets.append(carnet.stem)
        if mesure["plus_longue_serie_code"] > max_suite:
            max_suite = mesure["plus_longue_serie_code"]
            max_suite_carnets = [carnet.stem]
        elif mesure["plus_longue_serie_code"] == max_suite:
            max_suite_carnets.append(carnet.stem)
    for etape in etapes.values():
        etape["titres"] = sorted(etape["titres"])
    durees = sorted(durees, reverse=True)
    max_duree = durees[0][0] if durees else 0
    return {
        "serie": serie.as_posix(),
        "carnets": len(carnets),
        "carnets_illisibles": illisibles,
        "familles": sorted({e["famille"] for e in etapes.values()}),
        "etapes": [etapes[k] for k in sorted(etapes, key=lambda k: (etapes[k]["famille"], etapes[k]["etape"]))],
        "max_cellules_code_carnet": {"valeur": max_code, "carnets": sorted(max_code_carnets)},
        "max_serie_code": {"valeur": max_suite, "carnets": sorted(max_suite_carnets)},
        "max_duree_declaree": {
            "valeur": max_duree,
            "carnets": sorted(stem for minutes, stem in durees if minutes == max_duree),
        },
        "declarations": declarations,
        "etapes_sans_prerequis": sorted(
            e["cle"]
            for e in etapes.values()
            if e["prerequis_declares"] == 0 and e["etape"] != "(sans numero)"
        ),
        "durees_declarees": durees,
    }


def _analyser_plafonds(fichier: Path) -> tuple[dict[str, float], list[str]]:
    """Plafonds declares d'un profil, et lignes de plafond qui n'en donnent pas.

    La seconde liste porte les lignes dont la cle est un plafond connu mais dont
    la valeur n'est pas un nombre fini (``abc``, ``nan``, ``inf``, vide).
    """
    plafonds: dict[str, float] = {}
    illisibles: list[str] = []
    for ligne in fichier.read_text(encoding="utf-8").splitlines():
        ligne = ligne.strip()
        if not ligne or ligne.startswith("#") or "=" not in ligne:
            continue
        cle, _, valeur = ligne.partition("=")
        cle = cle.strip()
        if cle not in PLAFONDS:
            continue
        try:
            nombre = float(valeur.strip())
        except ValueError:
            nombre = math.nan
        if math.isfinite(nombre):
            plafonds[cle] = nombre
        else:
            illisibles.append(ligne)
    return plafonds, illisibles


def _lire_plafonds(fichier: Path) -> dict[str, float]:
    """Lit les plafonds declares d'un document de profil (``cle = valeur``)."""
    return _analyser_plafonds(fichier)[0]


def _lacunes(mesures: dict, plafonds: dict | None, plafonds_illisibles: list[str]) -> list[str]:
    """Ce qui empeche de conclure ; ``plafonds`` vaut ``None`` sans ``--profile``."""
    lacunes = [
        f"carnet illisible : {item['chemin']} ({item['raison']})"
        for item in mesures["carnets_illisibles"]
    ]
    if mesures["carnets"] == 0:
        lacunes.append("aucun carnet dans la serie")
    lacunes.extend(f"plafond illisible : {ligne}" for ligne in plafonds_illisibles)
    if plafonds is None:
        return lacunes
    ecrits = set(plafonds) | {ligne.partition("=")[0].strip() for ligne in plafonds_illisibles}
    lacunes.extend(f"plafond absent du profil : {cle}" for cle in MESURABLES if cle not in ecrits)
    if "duree_seance_max" in plafonds and mesures["carnets"] and not mesures["durees_declarees"]:
        lacunes.append("duree_seance_max sans mesure : aucun carnet ne declare de duree")
    return lacunes


def _verifier(mesures: dict, plafonds: dict) -> list[dict]:
    """Compare les mesures aux plafonds declares ; rend la liste des depassements."""
    return [
        {
            "portee": "carnet",
            "plafond": cle,
            "mesure": mesures[mesure]["valeur"],
            "valeur": plafonds[cle],
            "carnets": mesures[mesure]["carnets"],
        }
        for cle, mesure in MESURABLES.items()
        if cle in plafonds and mesures[mesure]["valeur"] > plafonds[cle]
    ]


def _tableau(mesures: dict) -> str:
    """Rendu texte du tableau par etape."""
    entete = (
        f"{'famille':>14} {'etape':>6} {'carnets':>8} {'python':>7} {'code':>6} "
        f"{'suite':>6} {'prereq':>7} {'nav':>5}"
    )
    lignes = [entete, "-" * len(entete)]
    for etape in mesures["etapes"]:
        lignes.append(
            f"{etape['famille']:>14} {etape['etape']:>6} {etape['carnets']:>8} "
            f"{etape['carnets_python']:>7} "
            f"{etape['cellules_code']:>6} {etape['plus_longue_serie_code']:>6} "
            f"{etape['prerequis_declares']:>7} {etape['navigation']:>5}"
        )
    return "\n".join(lignes)


def main(argv: list[str] | None = None) -> int:
    """Point d'entree de l'organe."""
    parseur = argparse.ArgumentParser(description=__doc__)
    parseur.add_argument("--series", required=True, type=Path, help="dossier de la serie")
    parseur.add_argument("--profile", type=Path, help="document de profil (plafonds declares)")
    parseur.add_argument("--json", action="store_true", help="sortie JSON")
    args = parseur.parse_args(argv)

    if not args.series.is_dir():
        parseur.error(f"serie introuvable : {args.series}")
    if args.profile and not args.profile.is_file():
        parseur.error(f"profil introuvable : {args.profile}")
    mesures = mesurer(args.series)
    plafonds, plafonds_illisibles = (
        _analyser_plafonds(args.profile) if args.profile else (None, [])
    )
    depassements = _verifier(mesures, plafonds) if plafonds else []
    lacunes = _lacunes(mesures, plafonds, plafonds_illisibles)
    code = DEPASSEMENT if depassements else NON_CONCLUANT if lacunes else CONFORME

    if args.json:
        print(
            json.dumps(
                {"mesures": mesures, "depassements": depassements, "lacunes": lacunes},
                ensure_ascii=False,
                indent=2,
            )
        )
        return code

    print(f"Serie : {mesures['serie']} -- {mesures['carnets']} carnets")
    print(_tableau(mesures))
    declarations = mesures["declarations"]
    print(
        f"\nDeclarations en en-tete : prerequis {declarations['prerequis']}, "
        f"duree {declarations['duree']}, objectifs {declarations['objectifs']}, "
        f"navigation {declarations['navigation']}"
    )
    print(
        f"Carnet le plus long : {mesures['max_cellules_code_carnet']['valeur']} cellules de code "
        f"(suite consecutive max {mesures['max_serie_code']['valeur']})"
    )
    if mesures["etapes_sans_prerequis"]:
        print(
            "Etapes sans prerequis declare : "
            + ", ".join(mesures["etapes_sans_prerequis"])
        )
    if args.profile:
        if depassements:
            print(f"\n{len(depassements)} depassement(s) de plafond :")
            for item in depassements:
                print(
                    f"  {item['plafond']} : {item['mesure']} > {item['valeur']} "
                    f"({', '.join(item['carnets'][:5])})"
                )
        elif not lacunes:
            print("\nAucun depassement des plafonds declares.")
    if lacunes:
        print(f"\nMesure non concluante, {len(lacunes)} lacune(s) :")
        for lacune in lacunes:
            print(f"  {lacune}")
    return code


if __name__ == "__main__":
    raise SystemExit(main())
