"""Date de naissance et modifications de chaque carnet vivant d'une serie, renommages suivis.

    python scripts/plantes/bouquet/histoire.py            # resume de toutes les series
    python scripts/plantes/bouquet/histoire.py Search     # detail d'une serie, en JSON
"""
from __future__ import annotations

import collections
import json
import pathlib
import re
import subprocess
import sys
from collections.abc import Iterable

RACINE = pathlib.Path(__file__).resolve().parents[3]
sys.path.insert(0, str(RACINE / "scripts" / "gource"))

from journal_par_noyau import CATALOGUE, PREFIXE, Familles  # noqa: E402

LANGAGE = re.compile(r"[-_ ](python|csharp|rust|lean)$", re.I)


def journal(depot: pathlib.Path = RACINE, motif: str = "*.ipynb") -> list[str]:
    """Le journal git des carnets (ou d'un autre motif), du plus ancien au plus recent."""
    commande = ["git", "-C", str(depot), "-c", "core.quotepath=off", "log", "--reverse", "--no-merges",
                "--format=@%ct", "--name-status", "-M", "HEAD", "--", motif]
    return subprocess.run(commande, capture_output=True, check=True, encoding="utf-8").stdout.splitlines()


def vivants(lignes: Iterable[str]) -> dict[str, list[int]]:
    """Pour chaque carnet encore present : les instants de sa naissance puis de ses modifications."""
    etat: dict[str, list[int]] = {}
    disparus: dict[str, list[int]] = {}      # un carnet efface puis recree ailleurs garde son histoire
    t = 0
    for ligne in lignes:
        if ligne.startswith("@"):
            t = max(t, int(ligne[1:]))
            continue
        champs = ligne.split("\t")
        if len(champs) < 2:
            continue
        geste, chemin = champs[0][0], champs[1]
        nom = champs[-1].rsplit("/", 1)[-1] if champs[-1].endswith(".ipynb") else champs[-1]
        if geste == "R":
            etat[champs[2]] = (etat.pop(chemin, None) or [t]) + [t]
        elif geste == "C":
            etat[champs[2]] = [t]
        elif geste == "D":
            histoire = etat.pop(chemin, None)
            if histoire:
                disparus[nom] = histoire
        elif geste == "A":
            etat[chemin] = disparus.pop(nom, []) + [t]
        else:
            etat.setdefault(chemin, []).append(t)
    return etat


def serie(nom: str, etat: dict[str, list[int]], familles: Familles) -> list[dict]:
    """Les carnets d'une serie, par ordre de naissance. Les dossiers `_archive` n'y sont pas."""
    carnets = []
    for chemin, instants in etat.items():
        relatif = chemin.removeprefix(PREFIXE)
        if not relatif.startswith(nom + "/"):
            continue
        dossier, _, fichier = relatif.rpartition("/")
        dossier = dossier.removeprefix(nom).strip("/")
        if any(partie.startswith("_") for partie in dossier.split("/")):
            continue
        carnets.append({"chemin": relatif, "dossier": dossier, "lecon": LANGAGE.sub("", fichier[:-6]),
                        "langage": familles.de(chemin), "ne": instants[0], "touches": instants[1:]})
    return sorted(carnets, key=lambda c: (c["ne"], c["chemin"]))


def soutiens(nom: str, etat: dict[str, list[int]]) -> tuple[dict[str, list[int]], dict[str, list[int]]]:
    """Ce qui nourrit une serie sans etre un carnet : naissances des fichiers par partie, des modules par projet Lean.

    Un projet Lean est un dossier de la serie qui porte un `lakefile`. Les fichiers poses a la racine de la
    serie, et les dossiers sans carnet qui ne sont pas des projets Lean, ne sont pas comptes.
    """
    fichiers = {c.removeprefix(PREFIXE + nom + "/"): t[0] for c, t in etat.items() if c.startswith(PREFIXE + nom + "/")}
    avec_carnets = {c.split("/")[0] for c in fichiers if c.endswith(".ipynb")}
    projets = {c.split("/")[0] for c in fichiers if "/" in c and c.rsplit("/", 1)[-1].startswith("lakefile")}
    parties: dict[str, list[int]] = collections.defaultdict(list)
    modules: dict[str, list[int]] = collections.defaultdict(list)
    for chemin, ne in fichiers.items():
        dossier, *reste = chemin.split("/")
        if not reste or any(x.startswith((".", "_")) for x in [dossier, *reste]):
            continue
        if dossier in projets:
            if chemin.endswith(".lean") and not reste[-1].startswith("lakefile"):
                modules[dossier].append(ne)
        elif dossier in avec_carnets and not chemin.endswith(".ipynb"):
            parties[dossier].append(ne)
    return {k: sorted(v) for k, v in parties.items()}, {k: sorted(v) for k, v in modules.items()}


def charger() -> tuple[dict[str, list[int]], Familles]:
    return vivants(journal()), Familles(json.loads(CATALOGUE.read_text(encoding="utf-8")), RACINE)


def main() -> None:
    etat, familles = charger()
    if len(sys.argv) > 1:
        print(json.dumps(serie(sys.argv[1], etat, familles), ensure_ascii=False, indent=1))
        return
    for nom in sorted({c.removeprefix(PREFIXE).split("/")[0] for c in etat if "/" in c.removeprefix(PREFIXE)}):
        parties = collections.defaultdict(list)
        for carnet in serie(nom, etat, familles):
            parties[carnet["dossier"].split("/")[0]].append(carnet)
        detail = (f"{k or '.'} : {len({(c['dossier'], c['lecon']) for c in v})} lecons, {len(v)} carnets"
                  for k, v in sorted(parties.items(), key=lambda kv: -len(kv[1])))
        print(f"{nom} | " + " ; ".join(detail))


if __name__ == "__main__":
    main()
