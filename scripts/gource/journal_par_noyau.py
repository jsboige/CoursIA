#!/usr/bin/env python3
"""Journal Gource ou chaque carnet porte la couleur de son noyau.

Gource accepte une couleur par fichier dans son format `custom` :
`horodatage|utilisateur|action|chemin|RRGGBB`. Ce script lit l'historique git de
`main`, retrouve la technologie de chaque carnet et ecrit ce journal. Aucun patch
de Gource n'est necessaire pour les couleurs.

La technologie vient du catalogue genere, puis, pour un carnet que le catalogue
ecarte, du carnet lui-meme, lu par l'organe du catalogue (`technology_for`).

Deux portees :
- `carnets` (defaut) : les seuls `.ipynb` de `MyIA.AI.Notebooks/`, sans ce
  prefixe, pour que les series partent de la racine de l'arbre ;
- `depot` : tous les fichiers, les carnets en couleur et le reste en gris.

Le champ utilisateur est une constante : aucun nom d'auteur n'entre dans le
journal. Un carnet retire ou deplace depuis n'est ni au catalogue ni sur le
disque : sa couleur vient alors de son nom, et a defaut il est range sous `Autre`.

Usage :
    python scripts/gource/journal_par_noyau.py --out arbre.log
    python scripts/gource/journal_par_noyau.py --portee depot --out depot.log
"""

from __future__ import annotations

import argparse
import json
import re
import subprocess
import sys
from collections import Counter, defaultdict
from collections.abc import Iterable, Iterator
from pathlib import Path

RACINE = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(RACINE / "scripts" / "notebook_tools"))
from catalog_technologies import technology_for  # noqa: E402

CATALOGUE = RACINE / "COURSE_CATALOG.generated.json"
PREFIXE = "MyIA.AI.Notebooks/"
UTILISATEUR = "x"

COULEURS = {
    "Python": "4DAEF2",
    "C#": "B57BEE",
    "Rust": "F5793B",
    "Lean": "FFD84A",
    "Autre": "565C57",
}
GRIS_HORS_CARNET = "3E4440"

#: Libelles publies par `catalog_technologies.py`.
FAMILLES = {"Python": "Python", ".NET (C#)": "C#", "Rust": "Rust", "Lean 4": "Lean"}

#: Repli sur le nom de fichier, dans l'ordre : `Lean-3-Python` est ecrit en
#: Python, donc le suffixe de langage passe avant le nom de la serie.
MOTIFS = (
    (re.compile(r"rust", re.I), "Rust"),
    (re.compile(r"csharp|c#|dotnet|\.net", re.I), "C#"),
    (re.compile(r"python", re.I), "Python"),
    (re.compile(r"lean", re.I), "Lean"),
)


def est_carnet(chemin: str) -> bool:
    return chemin.startswith(PREFIXE) and chemin.endswith(".ipynb")


class Familles:
    """Famille de langage d'un carnet, du signal le plus sur au plus faible."""

    def __init__(self, entrees: Iterable[dict], depot: Path | None = None):
        self.depot = depot
        self.par_chemin: dict[str, str] = {}
        noms: dict[str, set[str]] = defaultdict(set)
        for entree in entrees:
            chemin = PREFIXE + str(entree["path"]).removeprefix(PREFIXE)
            famille = FAMILLES.get(str(entree.get("technology")), "Autre")
            self.par_chemin[chemin] = famille
            noms[chemin.rsplit("/", 1)[-1]].add(famille)
        # Un nom partage par deux langages ne dit rien : il n'est pas retenu.
        self.par_nom = {nom: next(iter(f)) for nom, f in noms.items() if len(f) == 1}

    def de(self, chemin: str) -> str:
        if chemin not in self.par_chemin:
            self.par_chemin[chemin] = self._lue(chemin) or self._devinee(chemin)
        return self.par_chemin[chemin]

    def _lue(self, chemin: str) -> str | None:
        """Famille lue dans le carnet, s'il existe encore et se laisse lire."""
        fichier = self.depot / chemin if self.depot else None
        if fichier is None or not fichier.is_file():
            return None
        try:
            return FAMILLES.get(technology_for(json.loads(fichier.read_text(encoding="utf-8"))))
        except ValueError:
            return None

    def _devinee(self, chemin: str) -> str:
        nom = chemin.rsplit("/", 1)[-1]
        if nom in self.par_nom:
            return self.par_nom[nom]
        for motif, famille in MOTIFS:
            if motif.search(nom):
                return famille
        return "Autre"


def lire_git(depot: Path, reference: str) -> str:
    """Historique de premier parent, du plus ancien au plus recent.

    `-m` fait lister a une fusion les fichiers qu'elle apporte ; `--no-renames`
    rend un deplacement comme un retrait suivi d'un ajout, ce que Gource attend.
    """
    commande = [
        "git", "-c", "core.quotepath=off", "log", "--first-parent", "--reverse", "--no-renames",
        "-m", "--name-status", "--pretty=format:@%ct", reference,
    ]
    sortie = subprocess.run(commande, cwd=depot, capture_output=True, check=True).stdout
    return sortie.decode("utf-8", "replace")


def evenements(sortie_git: str) -> Iterator[tuple[int, str, str]]:
    """(horodatage, action A/M/D, chemin), horodatages jamais decroissants.

    Gource ignore un evenement plus ancien que le precedent ; la date d'un
    commit peut reculer (horloge, rejeu), elle est donc ramenee au maximum vu.
    """
    instant = 0
    for ligne in sortie_git.splitlines():
        if ligne.startswith("@") and ligne[1:].isdigit():
            instant = max(instant, int(ligne[1:]))
        elif "\t" in ligne:
            action, chemin = ligne.split("\t", 1)
            yield instant, action[0] if action[0] in "AMD" else "M", chemin


def lignes_journal(evts: Iterable[tuple[int, str, str]], familles: Familles, portee: str) -> Iterator[str]:
    for instant, action, chemin in evts:
        if est_carnet(chemin):
            couleur = COULEURS[familles.de(chemin)]
            visible = chemin.removeprefix(PREFIXE) if portee == "carnets" else chemin
        elif portee == "depot":
            couleur, visible = GRIS_HORS_CARNET, chemin
        else:
            continue
        yield f"{instant}|{UTILISATEUR}|{action}|{visible}|{couleur}"


def carnets_vivants(evts: Iterable[tuple[int, str, str]], familles: Familles) -> Counter:
    """Carnets presents a la fin de l'historique, par famille."""
    vivants: dict[str, str] = {}
    for _, action, chemin in evts:
        if est_carnet(chemin):
            if action == "D":
                vivants.pop(chemin, None)
            else:
                vivants[chemin] = familles.de(chemin)
    return Counter(vivants.values())


def main(argv: list[str] | None = None) -> int:
    analyse = argparse.ArgumentParser(description=(__doc__ or "").splitlines()[0])
    analyse.add_argument("--depot", type=Path, default=RACINE)
    analyse.add_argument("--reference", default="origin/main")
    analyse.add_argument("--catalogue", type=Path, default=CATALOGUE)
    analyse.add_argument("--portee", choices=("carnets", "depot"), default="carnets")
    analyse.add_argument("--out", type=Path, required=True)
    options = analyse.parse_args(argv)

    familles = Familles(json.loads(options.catalogue.read_text(encoding="utf-8")), options.depot)
    evts = list(evenements(lire_git(options.depot, options.reference)))
    lignes = list(lignes_journal(evts, familles, options.portee))
    if not lignes:
        print("aucun evenement : reference ou portee a verifier", file=sys.stderr)
        return 1
    options.out.write_text("\n".join(lignes) + "\n", encoding="utf-8", newline="\n")

    comptes = carnets_vivants(evts, familles)
    detail = ", ".join(f"{nom} {nombre}" for nom, nombre in comptes.most_common())
    print(f"{len(lignes)} evenements ; {sum(comptes.values())} carnets vivants : {detail}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
