#!/usr/bin/env python3
"""Lecture en tableaux des deux sondes exploratoires du volet A de PT-16 (#27376).

Lit les sorties JSON de la sonde des masques et de la sonde de protection, pour
les graines pilotes 1000 a 1004, et les rend en tableaux markdown. Une case porte
la moyenne sur les graines lues, puis l'etendue [min-max] ; la virgule est le
separateur decimal, comme dans les documents du depot.

Usage :

    python scripts/research/sleep_weights_probes_tables.py <masques|protection> <dossier>

Le dossier contient les fichiers `masques-<graine>.json` et `protection-<graine>.json`
ecrits par `sleep_weights_masks.py` et `sleep_weights_protection.py`. Seules les
graines presentes sont lues : un dossier partiel donne un tableau partiel.

Ne rend aucun verdict : des mesures, moyenne et etendue par graine lue. Chaque
fonction de tableau rend une chaine ; seul `main` ecrit sur la sortie standard.

Codes de retour : 0 tableaux ecrits ; 1 aucun fichier pour la sonde demandee ;
2 usage incorrect.
"""

from __future__ import annotations

import argparse
import json
import pathlib
import re
import sys

GRAINES_PILOTES = (1000, 1001, 1002, 1003, 1004)
RE_TACHE = re.compile(r"^tache(\d+)$")
RE_SELECTIVITE = re.compile(r"^expert(\d+)_couche(\d+)_tache(\d+)$")
RE_PORTE = re.compile(r"^expert(\d+)_tache(\d+)$")

#: Les deux familles de points du bras `sommeil` : prefixe, cle eteinte, cle restreinte, cle d'amplitude.
FAMILLES = (
    ("veille", "W", "sans_rapide", "rapide", "amplitude_rapide"),
    ("sommeil", "S", "sans_le_neuf", "neuf", "amplitude_neuf"),
)


def _nombre(valeur: float, decimales: int) -> str:
    """Un nombre en francais : la virgule remplace le point."""
    return f"{valeur:.{decimales}f}".replace(".", ",")


def _stat(valeurs: list[float | None]) -> str:
    """Case d'un tableau : moyenne [min-max] sur les graines, les valeurs absentes ignorees."""
    retenues = [v for v in valeurs if v is not None]
    if not retenues:
        return "-"
    moyenne = sum(retenues) / len(retenues)
    separateur = " a " if min(retenues) < 0 else "-"
    return f"{_nombre(moyenne, 3)} [{_nombre(min(retenues), 2)}{separateur}{_nombre(max(retenues), 2)}]"


def _charge(dossier: pathlib.Path, sonde: str) -> dict[int, dict]:
    """Les sorties JSON de la sonde, pour les graines pilotes presentes."""
    out: dict[int, dict] = {}
    for graine in GRAINES_PILOTES:
        chemin = dossier / f"{sonde}-{graine}.json"
        if chemin.is_file():
            out[graine] = json.loads(chemin.read_text(encoding="utf-8"))
    return out


def _ligne(titre: str, cellules: list[str]) -> str:
    """Une ligne de tableau markdown."""
    return "| " + " | ".join([titre, *cellules]) + " |"


def _entete(colonnes: list[str]) -> str:
    """L'entete d'un tableau markdown et sa ligne de separation."""
    return _ligne(colonnes[0], colonnes[1:]) + "\n|" + "---|" * len(colonnes)


def _indice(tache: str) -> int:
    """L'indice d'une tache : `tache2` donne 2."""
    trouve = RE_TACHE.match(tache)
    return int(trouve.group(1)) if trouve else 0


def _taches(mesure: dict) -> list[str]:
    """Les taches d'une mesure, dans l'ordre des indices."""
    return sorted(mesure, key=_indice)


def _etat(donnee: dict, point: str) -> dict:
    """L'etat mesure au point ; la sonde le range sous `etat`."""
    bloc = donnee["points"][point]
    return bloc["etat"] if "etat" in bloc else bloc


def _valeurs(donnees: dict[int, dict], chemin: list[str], tache: str, champ: str) -> list[float | None]:
    """Le champ `champ` de la tache `tache`, lu dans chaque graine ; absent = `None`."""
    out: list[float | None] = []
    for donnee in donnees.values():
        courant: dict = donnee
        for clef in chemin:
            courant = courant.get(clef, {})
        bloc = courant.get(tache, {})
        out.append(bloc.get(champ))
    return out


def _valeurs_etat(donnees: dict[int, dict], point: str, tache: str, champ: str) -> list[float | None]:
    """Le champ de l'etat mesure au point, lu dans chaque graine ; absent = `None`."""
    out: list[float | None] = []
    for donnee in donnees.values():
        bloc = _etat(donnee, point)
        out.append(bloc.get(tache, {}).get(champ))
    return out


def _table_etat(donnees: dict[int, dict]) -> str:
    """Etat (test_id) a chaque point, moyenne et etendue sur les graines lues."""
    premier = next(iter(donnees.values()))
    points = list(premier["points"])
    taches = _taches(_etat(premier, points[0]))
    lignes = [_entete(["point", *taches])]
    for point in points:
        cellules = [_stat(_valeurs_etat(donnees, point, t, "test_id")) for t in taches]
        lignes.append(_ligne(point, cellules))
    return "\n".join(lignes)


def _table_branche(donnees: dict[int, dict], famille: str, point: str, cle_sans: str, cle_restr: str) -> str:
    """Une case par tache : etat complet, branche eteinte, branche restreinte a une categorie."""
    premier = next(iter(donnees.values()))
    categories = list(premier["points"][point][cle_restr])
    taches = _taches(_etat(premier, point))
    colonnes = ["tache", "etat", cle_sans, *categories]
    if famille == "sommeil":
        colonnes.append("neuf_seul")
    lignes = [_entete(colonnes)]
    for tache in taches:
        cellules = [_stat(_valeurs_etat(donnees, point, tache, "test_id"))]
        cellules.append(_stat(_valeurs(donnees, ["points", point, cle_sans], tache, "test_id")))
        for categorie in categories:
            cellules.append(
                _stat(_valeurs(donnees, ["points", point, cle_restr, categorie], tache, "test_id"))
            )
        if famille == "sommeil":
            cellules.append(_stat(_valeurs(donnees, ["points", point, "neuf_seul"], tache, "test_id")))
        lignes.append(_ligne(tache, cellules))
    return "\n".join(lignes)


def _table_amplitude(donnees: dict[int, dict], point: str, cle_amp: str) -> str:
    """Amplitude relative de la branche : sortie rapportee a l'entree du bloc."""
    premier = next(iter(donnees.values()))
    amplitude = premier["points"][point][cle_amp]
    taches = list(amplitude)
    cles = list(next(iter(amplitude.values())))
    lignes = [_entete(["tache", *cles])]
    for tache in taches:
        cellules = [
            _stat([d["points"][point][cle_amp][tache][cle] for d in donnees.values()]) for cle in cles
        ]
        lignes.append(_ligne(tache, cellules))
    return "\n".join(lignes)


def _table_sous_ensembles(donnees: dict[int, dict]) -> str:
    """A S3, la precision (test_id) sous chaque sous-ensemble d'experts."""
    premier = next(iter(donnees.values()))
    sous = list(premier["sous_ensembles_S3"])
    taches = _taches(premier["sous_ensembles_S3"][sous[0]])
    lignes = [_entete(["experts actifs", *taches])]
    for cle in sous:
        cellules = [_stat([d["sous_ensembles_S3"][cle][t]["test_id"] for d in donnees.values()]) for t in taches]
        lignes.append(_ligne(cle, cellules))
    return "\n".join(lignes)


def _cle_experts(tache: str) -> str:
    """Le sous-ensemble d'experts de la tache : aucun pour la tache 0, puis 0, puis 0,1, puis 0,1,2."""
    return ",".join(str(k) for k in range(_indice(tache))) or "aucun"


def _table_routage_parfait(donnees: dict[int, dict]) -> str:
    """Borne du routage parfait a S3 : ce que donnerait un routage sans erreur.

    Pour la tache t, la precision a S3 quand seuls les experts 0..t-1 agissent
    (sous-ensemble `aucun`, `0`, `0,1`, `0,1,2`) ; a cote, l'etat mesure a S3.
    La ligne du bas est la moyenne sur les taches, calculee par graine puis
    agregee sur les graines, comme les autres cases.
    """
    premier = next(iter(donnees.values()))
    taches = _taches(_etat(premier, "S3"))
    lignes = [_entete(["tache", "routage parfait", "etat mesure a S3"])]
    for tache in taches:
        cle = _cle_experts(tache)
        parfait = _stat([d["sous_ensembles_S3"][cle][tache]["test_id"] for d in donnees.values()])
        mesure = _stat([d["points"]["S3"]["etat"][tache]["test_id"] for d in donnees.values()])
        lignes.append(_ligne(tache, [parfait, mesure]))
    par_graine = []
    for d in donnees.values():
        sous = d["sous_ensembles_S3"]
        etat_s3 = d["points"]["S3"]["etat"]
        parfaits = [sous[_cle_experts(t)][t]["test_id"] for t in taches]
        mesures = [etat_s3[t]["test_id"] for t in taches]
        par_graine.append((sum(parfaits) / len(parfaits), sum(mesures) / len(mesures)))
    lignes.append(
        _ligne(
            "moyenne",
            [_stat([m[0] for m in par_graine]), _stat([m[1] for m in par_graine])],
        )
    )
    return "\n".join(lignes)


def masques(donnees: dict[int, dict]) -> str:
    """Toutes les tables de la sonde des masques."""
    morceaux = [f"# Sonde des masques -- graines lues : {sorted(donnees)}"]
    morceaux.append("controles : " + repr({g: x.get("controles_tous_vrais") for g, x in donnees.items()}))
    for graine, x in donnees.items():
        faux = {k: v for k, v in x["controles"].items() if not all(v)}
        if faux:
            morceaux.append(f"  graine {graine} controles faux : {faux}")
    morceaux.append("## Etat (test_id), moyenne [min-max] sur les graines")
    morceaux.append(_table_etat(donnees))
    for famille, prefixe, cle_sans, cle_restr, cle_amp in FAMILLES:
        morceaux.append(f"## {famille} : ou passe l'effet de la branche neuve (test_id)")
        morceaux.append("colonnes : etat complet ; branche eteinte ; branche restreinte a une categorie de rangs")
        points = [p for p in next(iter(donnees.values()))["points"] if p.startswith(prefixe)]
        for point in points:
            morceaux.append(f"### {point}")
            morceaux.append(_table_branche(donnees, famille, point, cle_sans, cle_restr))
            morceaux.append("amplitude relative de la branche (sortie / entree du bloc) :")
            morceaux.append(_table_amplitude(donnees, point, cle_amp))
    morceaux.append("## S3 : precision (test_id) sous chaque sous-ensemble d'experts")
    morceaux.append(_table_sous_ensembles(donnees))
    morceaux.append("## Borne du routage parfait a S3")
    morceaux.append(_table_routage_parfait(donnees))
    return "\n\n".join(morceaux)


def _variantes(donnees: dict[int, dict]) -> list[str]:
    """Les variantes de la sonde de protection, dans l'ordre de la premiere graine."""
    return list(next(iter(donnees.values()))["variantes"])


def _variante(donnees: dict[int, dict], nom: str) -> dict[int, dict]:
    """Les grains de la variante `nom`, pour les graines qui l'ont produite."""
    return {g: d["variantes"][nom] for g, d in donnees.items() if nom in d["variantes"]}


def _table_variante(donnees: dict[int, dict], nom: str) -> str:
    """Etat (test_id) a chaque point d'une variante."""
    variante = _variante(donnees, nom)
    premier = next(iter(variante.values()))
    points = list(premier["points"])
    taches = _taches(premier["points"][points[0]])
    lignes = [_entete(["point", *taches])]
    for point in points:
        cellules = [
            _stat([v["points"][point][t]["test_id"] for v in variante.values()]) for t in taches
        ]
        lignes.append(_ligne(point, cellules))
    return "\n".join(lignes)


def _ligne_secondes(donnees: dict[int, dict], nom: str) -> str:
    """Le temps de veille et de sommeil, par graine."""
    morceaux = []
    for graine, v in _variante(donnees, nom).items():
        secondes = v["secondes"]
        morceaux.append(
            f"graine {graine} : veille {_nombre(secondes['veille'], 1)} s, sommeil {_nombre(secondes['sommeil'], 1)} s"
        )
    return "secondes veille/sommeil : " + " ; ".join(morceaux)


def _table_synthese(donnees: dict[int, dict]) -> str:
    """Synthese par variante : acquis, distille, garde, moyenne a S3."""
    premier = next(iter(donnees.values()))
    nom0 = _variantes(donnees)[0]
    taches = _taches(premier["variantes"][nom0]["points"]["T0"])
    acquises = taches[1:]
    gardes = taches[1:3]
    colonnes = [
        "variante",
        f"{taches[0]} T0",
        f"{taches[0]} S1",
        f"{taches[0]} S3",
        "acquis W",
        "distille S",
        "garde S3 (t=1,2)",
        "moyenne taches S3",
    ]
    lignes = [_entete(colonnes)]
    for nom in _variantes(donnees):
        points = [v["points"] for v in _variante(donnees, nom).values()]
        acquis = [
            sum(p[f"W{_indice(t)}"][t]["test_id"] for t in acquises) / len(acquises) for p in points
        ]
        distille = [
            sum(p[f"S{_indice(t)}"][t]["test_id"] for t in acquises) / len(acquises) for p in points
        ]
        garde = [sum(p["S3"][t]["test_id"] for t in gardes) / len(gardes) for p in points]
        tout = [sum(p["S3"][t]["test_id"] for t in taches) / len(taches) for p in points]
        lignes.append(
            _ligne(
                nom,
                [
                    _stat([p["T0"][taches[0]]["test_id"] for p in points]),
                    _stat([p["S1"][taches[0]]["test_id"] for p in points]),
                    _stat([p["S3"][taches[0]]["test_id"] for p in points]),
                    _stat(acquis),
                    _stat(distille),
                    _stat(garde),
                    _stat(tout),
                ],
            )
        )
    return "\n".join(lignes)


def _table_ood(donnees: dict[int, dict]) -> str:
    """Hors gabarit (test_ood) a S3."""
    premier = next(iter(donnees.values()))
    nom0 = _variantes(donnees)[0]
    taches = _taches(premier["variantes"][nom0]["points"]["S3"])
    lignes = [_entete(["variante", *taches])]
    for nom in _variantes(donnees):
        variante = _variante(donnees, nom)
        cellules = [_stat([v["points"]["S3"][t]["test_ood"] for v in variante.values()]) for t in taches]
        lignes.append(_ligne(nom, cellules))
    return "\n".join(lignes)


def _table_selectivite(donnees: dict[int, dict], nom: str) -> str:
    """A S3 : sortie de l'expert rapportee a l'entree du bloc, au rang de l'entite."""
    variante = _variante(donnees, nom)
    selectivite = {g: v["selectivite_S3"] for g, v in variante.items()}
    cles = list(next(iter(selectivite.values())))
    experts = sorted({int(RE_SELECTIVITE.match(c).group(1)) for c in cles})
    couches = sorted({int(RE_SELECTIVITE.match(c).group(2)) for c in cles})
    taches = sorted({int(RE_SELECTIVITE.match(c).group(3)) for c in cles})
    lignes = [_entete(["expert, couche", *[f"tache{t}" for t in taches]])]
    for expert in experts:
        for couche in couches:
            cellules = [
                _stat([s[f"expert{expert}_couche{couche}_tache{t}"]["entite"] for s in selectivite.values()])
                for t in taches
            ]
            lignes.append(_ligne(f"expert{expert} c{couche}", cellules))
    return "\n".join(lignes)


def _table_portes(donnees: dict[int, dict]) -> str:
    """A S3 : la porte moyenne de chaque expert sur les enonces de test de chaque tache."""
    variante = _variante(donnees, "routeur")
    portes = {g: v["portes_S3"] for g, v in variante.items()}
    cles = list(next(iter(portes.values())))
    experts = sorted({int(RE_PORTE.match(c).group(1)) for c in cles})
    taches = sorted({int(RE_PORTE.match(c).group(2)) for c in cles})
    lignes = [_entete(["expert", *[f"tache{t}" for t in taches]])]
    for expert in experts:
        cellules = [_stat([s[f"expert{expert}_tache{t}"] for s in portes.values()]) for t in taches]
        lignes.append(_ligne(f"expert{expert}", cellules))
    return "\n".join(lignes)


def _moyenne(valeurs: list[float]) -> float:
    """La moyenne d'une liste non vide."""
    return sum(valeurs) / len(valeurs)


def _table_veilles_appariees(donnees: dict[int, dict], repere: str) -> str:
    """Tache t apprise a Wt : ecart a la variante `repere`, graine par graine."""
    base = _variante(donnees, repere)
    acquises = _taches(next(iter(base.values()))["points"]["T0"])[1:]
    lignes = [_entete(["variante, point", *[str(g) for g in base], "moyenne"])]
    for nom in _variantes(donnees):
        if nom == repere:
            continue
        variante = _variante(donnees, nom)
        for tache in acquises:
            point = f"W{_indice(tache)}"
            ecarts = {
                g: variante[g]["points"][point][tache]["test_id"] - base[g]["points"][point][tache]["test_id"]
                for g in base
                if g in variante
            }
            cellules = [f"{ecarts[g]:+.3f}".replace(".", ",") if g in ecarts else "-" for g in base]
            moyenne = f"{_moyenne(list(ecarts.values())):+.3f}".replace(".", ",") if ecarts else "-"
            lignes.append(_ligne(f"{nom} {point}", [*cellules, moyenne]))
    return "\n".join(lignes)


def _table_deja_vues(donnees: dict[int, dict]) -> str:
    """Taches vues avant la veille t : leur moyenne a Wt puis a St ; et la tache t, de Wt a St."""
    nom0 = _variantes(donnees)[0]
    taches = _taches(next(iter(_variante(donnees, nom0).values()))["points"]["T0"])
    colonnes = [f"{quoi} {p}{_indice(t)}" for t in taches[1:] for quoi, p in (("vues", "W"), ("vues", "S"))]
    colonnes += [f"tache t, S{_indice(t)} - W{_indice(t)}" for t in taches[1:]]
    lignes = [_entete(["variante", *colonnes])]
    for nom in _variantes(donnees):
        points = [v["points"] for v in _variante(donnees, nom).values()]
        cellules = []
        for rang, tache in enumerate(taches[1:], start=1):
            for prefixe in ("W", "S"):
                etats = [p[f"{prefixe}{_indice(tache)}"] for p in points]
                cellules.append(_stat([_moyenne([e[t]["test_id"] for t in taches[:rang]]) for e in etats]))
        for tache in taches[1:]:
            n = _indice(tache)
            cellules.append(_stat([p[f"S{n}"][tache]["test_id"] - p[f"W{n}"][tache]["test_id"] for p in points]))
        lignes.append(_ligne(nom, cellules))
    return "\n".join(lignes)


def _table_routeur_tache0(donnees: dict[int, dict]) -> str:
    """Variante `routeur`, graine par graine : la tache 0 apres chaque sommeil, et ce que ses portes laissent."""
    variante = _variante(donnees, "routeur")
    premier = next(iter(variante.values()))
    points = [p for p in premier["points"] if p.startswith(("T", "S"))]
    experts = sorted(int(RE_PORTE.match(c).group(1)) for c in premier["portes_S3"] if c.endswith("_tache0"))
    lignes = [_entete(["graine", *points, *[f"porte expert{e}" for e in experts]])]
    for graine, v in variante.items():
        cellules = [_nombre(v["points"][p]["tache0"]["test_id"], 3) for p in points]
        cellules += [_nombre(v["portes_S3"][f"expert{e}_tache0"], 3) for e in experts]
        lignes.append(_ligne(str(graine), cellules))
    return "\n".join(lignes)


def protection(donnees: dict[int, dict]) -> str:
    """Toutes les tables de la sonde de protection."""
    morceaux = [f"# Sonde de protection -- graines lues : {sorted(donnees)}"]
    morceaux.append("controles : " + repr({g: x.get("controles") for g, x in donnees.items()}))
    for nom in _variantes(donnees):
        morceaux.append(f"## {nom} (graines {sorted(_variante(donnees, nom))}) -- test_id, moyenne [min-max]")
        morceaux.append(_table_variante(donnees, nom))
        morceaux.append(_ligne_secondes(donnees, nom))
    morceaux.append("## Synthese par variante (test_id, moyenne sur les graines)")
    morceaux.append("acquis = tache t a Wt ; distille = tache t a St ; garde = tache t a S3 ; tache 0 a T0 et a S3")
    morceaux.append(_table_synthese(donnees))
    morceaux.append("## Taches deja vues, pendant la veille t puis apres le sommeil t (test_id)")
    morceaux.append(_table_deja_vues(donnees))
    if "lineaire" in _variantes(donnees):
        morceaux.append("## Tache t apprise a Wt : ecart a `lineaire`, par graine (test_id)")
        morceaux.append(_table_veilles_appariees(donnees, "lineaire"))
    morceaux.append("## Hors gabarit (test_ood) a S3, moyenne [min-max]")
    morceaux.append(_table_ood(donnees))
    morceaux.append("## Selectivite a S3 : sortie de l'expert / entree du bloc, au rang de l'entite")
    for nom in _variantes(donnees):
        morceaux.append(f"### {nom}")
        morceaux.append(_table_selectivite(donnees, nom))
    if "routeur" in _variantes(donnees):
        morceaux.append("## Portes a S3 (variante routeur), moyenne [min-max]")
        morceaux.append(_table_portes(donnees))
        morceaux.append("## Routeur : tache 0 (test_id) apres chaque sommeil et ses portes a S3, par graine")
        morceaux.append(_table_routeur_tache0(donnees))
    return "\n\n".join(morceaux)


def main(argv: list[str] | None = None) -> int:
    """Ecrit les tableaux de la sonde demandee sur la sortie standard."""
    parser = argparse.ArgumentParser(description="Lecture en tableaux des sondes exploratoires de PT-16.")
    parser.add_argument("sonde", choices=["masques", "protection"], help="sonde a lire")
    parser.add_argument("dossier", type=pathlib.Path, help="dossier des sorties JSON")
    try:
        args = parser.parse_args(argv)
    except SystemExit as sortie:
        return int(sortie.code or 0)
    donnees = _charge(args.dossier, args.sonde)
    if not donnees:
        print(f"aucun fichier {args.sonde}-<graine>.json dans {args.dossier}", file=sys.stderr)
        return 1
    print({"masques": masques, "protection": protection}[args.sonde](donnees))
    return 0


if __name__ == "__main__":
    sys.exit(main())
