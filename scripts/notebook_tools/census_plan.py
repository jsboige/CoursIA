"""La lecture du README et la preuve du plan -- pour le census des
sous-series figees en vol (`census_frozen_subseries.py`, #29534).

Ce module est **extrait** du module du census : la regle du depot est qu'un
depassement de taille se paie en **extractant un module**, pas en relevant un
plafond. La lecture du README et la preuve du plan forment une unite
distincte du recensement (elles ne connaissent ni le verdict, ni les dates,
ni les issues) : elle a sa place ici.

Les deux fonctions travaillent par **attributs** (`family.number`,
`membre.path`, `membre.accr`) et n'importent donc aucun modele : le module
du census les re-exporte, et son API reste inchangee.
"""
from __future__ import annotations

import re
from pathlib import Path
from urllib.parse import unquote, urlsplit


def readme_for(repo_root: Path, rel_path: Path,
               notebooks_root: Path) -> Path | None:
    """Le README le plus proche qui parle de la famille.

    On remonte depuis le dossier du carnet vers la racine des carnets : le
    README trouve le premier est le plus specifique (celui de la sous-serie
    elle-meme s'il existe, sinon celui de la serie).
    """
    dossier = (repo_root / rel_path).parent
    racine = notebooks_root
    while True:
        candidat = dossier / "README.md"
        if candidat.is_file():
            return candidat
        if dossier == racine or racine not in dossier.parents:
            return None
        dossier = dossier.parent


def plan_in(readme_text: str, family, membres) -> tuple[bool, str | None]:
    """Le README annonce-t-il un plan pour cette famille ?

    Deux formes mesurees dans le depot :

    - le **lien vers un carnet de la famille** : la cible du lien est
      comparee **par nom de fichier** aux membres. Une mention en texte
      libre ne suffit pas -- `Lean-03` est une sous-chaine de `Lean-03b`, et
      une ligne qui cite une autre famille porterait le label sans designer
      le carnet ;
    - la **cellule de tableau** qui porte le numero ET l'accretion (``|
      13b |``) : elle ne vaut que si la famille porte une accretion -- le
      numero seul (``| 07 |``) designe un numero, pas un carnet.

    La preuve (la ligne qui porte la mention) est conservee : un verdict sans
    preuve lisible n'est pas opposable.
    """
    noms = {Path(membre.path).name for membre in membres}
    lignes = []
    cloture = None
    for ligne in readme_text.splitlines():
        fence = re.match(r"^ {0,3}(`{3,}|~{3,})", ligne)
        if fence:
            marque = fence.group(1)
            if cloture is None:
                cloture = marque
            elif (marque[0] == cloture[0] and len(marque) >= len(cloture)
                  and not ligne[fence.end():].strip()):
                cloture = None
            continue
        if cloture is None and not ligne.startswith(("    ", "\t")):
            lignes.append(ligne)
    for ligne in lignes:
        for cible in re.findall(r"\]\(([^)]+)\)", ligne):
            morceaux = cible.strip().split(maxsplit=1)
            if not morceaux:
                continue
            destination = morceaux[0].strip("<>")
            try:
                uri = urlsplit(destination)
            except ValueError:
                continue
            if not uri.scheme and not uri.netloc and Path(unquote(uri.path)).name in noms:
                return True, ligne.strip()[:200]
    accrs = sorted({membre.accr for membre in membres if membre.accr})
    for accr in accrs:
        motif = re.compile(r"\|\s*" + re.escape(family.number + accr) + r"\s*\|")
        for ligne in lignes:
            if motif.search(ligne):
                return True, ligne.strip()[:200]
    return False, None
