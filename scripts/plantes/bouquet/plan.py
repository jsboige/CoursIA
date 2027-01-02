"""Le plan d'un bouquet : la composition de la serie (series/*.json) et le temps du film."""
from __future__ import annotations

import bisect
import collections
import datetime
import re

DUREE, DEBUT = 22.0, 1.6        # secondes de pousse, et attente avant la premiere fleur
PART_CALENDRIER = 0.35          # le reste du temps avance carnet par carnet, sinon les lots s'ouvrent d'un coup
# `CSP-08b-Spatial-RCC8` : le numero nu est le palier du parcours, la lettre dit « ceci approfondit »
# (.claude/rules/notebook-accretion-numbering.md).
IDENTIFIANT = re.compile(r"^(?P<palier>.+?[-_ ]?\d{1,3})(?P<lettre>[a-z])?(?=[-_ ]|$)", re.I)


class Horloge:
    """Convertit un instant de l'historique en seconde du film."""

    def __init__(self, naissances: list[int]) -> None:
        n, t0, t1 = len(naissances), naissances[0], naissances[-1]
        self.naissances = naissances
        self.film = [DEBUT + DUREE * (PART_CALENDRIER * (u - t0) / max(1, t1 - t0) + (1 - PART_CALENDRIER) * i / max(1, n - 1))
                     for i, u in enumerate(naissances)]

    def __call__(self, instant: float) -> float:
        k = bisect.bisect_right(self.naissances, instant)
        if k == 0:
            return self.film[0]
        if k == len(self.naissances):
            return self.film[-1]
        a, b = self.naissances[k - 1], self.naissances[k]
        return self.film[k - 1] + (self.film[k] - self.film[k - 1]) * (instant - a) / max(1, b - a)


def mois(horloge: Horloge) -> list[list[float]]:
    """[seconde du film, annee, mois] pour chaque mois de la periode."""
    d = datetime.datetime.fromtimestamp(horloge.naissances[0], datetime.timezone.utc)
    annee, m, sortie = d.year, d.month, []
    while True:
        instant = datetime.datetime(annee, m, 1, tzinfo=datetime.timezone.utc).timestamp()
        if instant > horloge.naissances[-1]:
            return sortie
        sortie.append([round(horloge(instant), 2), annee, m])
        annee, m = (annee + 1, 1) if m == 12 else (annee, m + 1)


def paliers(carnets: list[dict]) -> list[dict]:
    """Regroupe les carnets d'une partie : un numero = un palier, ce qui le prolonge = ses rejets.

    Le carnet canonique est celui qui n'a pas de lettre. Un second titre sous le meme numero nu est un
    rejet lui aussi. Un palier sans carnet canonique garde son plus ancien rejet comme fleur de tete.
    """
    groupes: dict[str, dict[tuple[str, str], list[dict]]] = collections.OrderedDict()
    for c in carnets:
        m = IDENTIFIANT.match(c["lecon"])
        palier, lettre = (m["palier"].lower(), (m["lettre"] or "").lower()) if m else (c["lecon"], "")
        groupes.setdefault(palier, collections.OrderedDict()).setdefault((lettre, "" if lettre else c["lecon"]), []).append(c)
    sortie = []
    for membres in groupes.values():
        nus = [k for k in membres if not k[0]]
        tete = min(nus, key=lambda k: (-len(membres[k]), len(k[1]))) if nus else next(iter(membres))
        lecons = {k: {"nom": v[0]["lecon"], "t": v[0]["t"], "carnets": v} for k, v in membres.items()}
        sortie.append({**lecons[tete], "t": min(x["t"] for x in lecons.values()),
                       "rejets": [x for k, x in lecons.items() if k != tete]})
    return sorted(sortie, key=lambda p: p["t"])


def composer(composition: dict, carnets: list[dict], fichiers: dict[str, list[int]] | None = None,
             modules: dict[str, list[int]] | None = None) -> dict:
    """Joint l'historique aux tiges dessinees a la main.

    `fichiers` : naissances des fichiers de soutien de chaque partie, une feuille chacun ; `modules` :
    naissances des modules de chaque projet Lean, une penne de fougere chacun.
    """
    if not carnets:
        raise ValueError("serie sans carnet : rien a dessiner")
    fichiers, modules = fichiers or {}, modules or {}
    frondes = composition.get("frondes", {})
    if set(modules) != set(frondes):
        raise ValueError(f"projets Lean et frondes ne se repondent pas : {sorted(set(modules) ^ set(frondes))}")
    horloge = Horloge([c["ne"] for c in carnets])
    instants = horloge.film
    connues = set(composition["tiges"])
    absentes = {c["dossier"].split("/")[0] for c in carnets} - connues
    if absentes:
        raise ValueError(f"parties sans tige dans la composition : {sorted(absentes)}")
    branches = []
    for partie, tige in composition["tiges"].items():
        siens = [{"lecon": c["lecon"], "langage": c["langage"], "t": t, "chemin": c["chemin"],
                  "touches": sorted({round(horloge(u), 2) for u in c["touches"]})}
                 for c, t in zip(carnets, instants) if c["dossier"].split("/")[0] == partie]
        if not siens:
            raise ValueError(f"tige sans carnet : {partie}")
        branches.append({**tige, "paliers": paliers(siens), "rameaux": [round(horloge(u), 2) for u in fichiers.get(partie, [])]})
    return {**{k: v for k, v in composition.items() if k != "tiges"}, "duree": DEBUT + DUREE,
            "frondes": [{**v, "pennes": [round(horloge(u), 2) for u in modules[k]]} for k, v in frondes.items()],
            "mois": mois(horloge), "branches": branches}
