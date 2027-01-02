"""Genere les pages du parcours phare (issues #27553 et #27554, plis 3.2 et 3.3).

La page `docs/reference/parcours-phare.md` porte des mesures (temps de mur par
carnet, compte de modules jouables, caminhos perimes). Le garde `prose-counts`
refuse un compteur quantitatif dans la prose manuelle : les donnees quantitatives
sont tenues par un outil, pas par une page ecrite a la main.

Deux pages, deux roles, une seule source de chiffres : la page de mesure
`docs/reference/parcours-phare.md` (ce que la mesure dit, carnet par carnet) et la
page d'accueil `docs/curriculum/parcours-phare-accueil.md` (le parcours lui-meme : les modules
dans l'ordre, un bouton de lancement par module, la procedure de lancement).

Ce generateur est cet outil. Il assemble les gabarits
`docs/reference/parcours-phare.md.tmpl` et
`docs/curriculum/parcours-phare-accueil.md.tmpl` et
l'artefact de mesure `docs/reference/parcours-phare-mesures.json` (releve du
Codespace du 01/01/2027, transcrit depuis les journaux joints a l'issue). Les pages
produites portent l'en-tete « fichier genere — ne pas editer a la main » : le garde
l'accepte alors, parce que leurs chiffres sont recalculables.

Le bouton de lancement n'est pas pose a la main : son URL vient de l'organe des
boutons de lancement (pli 2.3, `scripts/notebook_tools/curriculum/launch_buttons.py`),
qui calcule l'eligibilite sur l'arbre. Un carnet dont le chemin a disparu rend le
controle rouge : une table qui cite des chemins perimes ne se joue pas.

Usage :

    python scripts/notebook_tools/build_parcours_phare.py            # ecrit la page
    python scripts/notebook_tools/build_parcours_phare.py --check    # verifie qu'elle est a jour
"""

from __future__ import annotations

import argparse
import json
import re
import sys
from pathlib import Path

#: L'organe des boutons de lancement est un module du meme dossier : l'import
#: doit suivre l'ajout du dossier au sys.path.
sys.path.insert(0, str(Path(__file__).resolve().parent))
from curriculum import launch_buttons  # noqa: E402

TEMPLATE_REL = "docs/reference/parcours-phare.md.tmpl"
MESURES_REL = "docs/reference/parcours-phare-mesures.json"
OUTPUT_REL = "docs/reference/parcours-phare.md"

#: La page d'accueil du parcours (pli 3.3) : meme artefact, meme mesure. Elle
#: vit dans le foyer des parcours pedagogiques (`docs/curriculum/`, carte de
#: `docs/README.md`) : la racine de `docs/` ne porte que des fichiers d'entree
#: (regle de la racine), et `docs/reference/` est un repertoire a plat dont la
#: cible est la structure (organ `check_flat_dirs.py`) — une page d'accueil ne
#: s'y ajoute pas.
PAGE_TEMPLATE_REL = "docs/curriculum/parcours-phare-accueil.md.tmpl"
PAGE_OUTPUT_REL = "docs/curriculum/parcours-phare-accueil.md"

#: Racine des carnets, pour les liens de la page d'accueil.
NOTEBOOKS_REL = "MyIA.AI.Notebooks"

#: Le referentiel des niveaux de sortie : la source des pre-requis de niveau.
NIVEAUX_REL = "docs/curriculum/niveaux.json"

#: Les quatre mouvements du parcours, chacun par ses prefixes de module. L'ordre
#: est celui de la page ; un module qui ne tombe dans aucun mouvement (ou dans
#: deux) est une erreur, jamais un silence.
MOUVEMENTS = (
    ("recherche", ("Search-",)),
    ("formalisation", ("Z3-", "SW-", "Argumentation-", "Planners-", "SC-")),
    ("decision", ("DecPyMC-", "GameTheory-")),
    ("apprentissage", ("MLC-", "SL-")),
)

PLACEHOLDER_RE = re.compile(r"\{\{([a-zA-Z0-9_.]+)\}\}")


def _repo_root(start: Path) -> Path:
    """Remonte jusqu'au premier repertoire qui porte ``.git``."""
    for candidate in [start, *start.parents]:
        if (candidate / ".git").exists():
            return candidate
    raise SystemExit(f"racine de depot introuvable au-dessus de {start}")


def _table_playable(mesures: dict) -> str:
    """Tableau markdown des modules jouables (module, chemin, temps de mur)."""
    lines = ["| Module | Chemin sur `main` (relatif à `MyIA.AI.Notebooks/`) | Temps |",
             "|---|---|---|"]
    for entry in mesures["playable"]:
        lines.append(f"| {entry['module']} | `{entry['path']}` | {entry['wall']} |")
    return "\n".join(lines)


def _table_failing(mesures: dict) -> str:
    """Tableau markdown des modules qui echouent (module, cause, nature)."""
    lines = ["| Module | Cause mesurée | Nature de l'obstacle |",
             "|---|---|---|"]
    for entry in mesures["failing"]:
        lines.append(f"| {entry['module']} | {entry['cause']} | {entry['nature']} |")
    return "\n".join(lines)


def _parcours_etapes(mesures: dict) -> str:
    """Chaine du parcours jouable : module (temps de mur), une fleche entre les etapes."""
    morceaux = [f"`{e['nom']}` ({e['wall']})" for e in mesures["parcours"]]
    lignes: list[str] = []
    courante: list[str] = []
    for morceau in morceaux:
        if courante and len(" → ".join(courante + [morceau])) > 78:
            lignes.append(" → ".join(courante))
            courante = []
        courante.append(morceau)
    if courante:
        lignes.append(" → ".join(courante))
    return "\n".join(lignes)


def _cwd_failing_liste(mesures: dict) -> str:
    """Liste des carnets qui n'echouent que selon le repertoire de travail."""
    noms = [f"`{nom}`" for nom in mesures["cwd_failing"]]
    coupure = (len(noms) + 1) // 2
    return ", ".join(noms[:coupure]) + ",\n" + ", ".join(noms[coupure:-1]) + " et " + noms[-1]


def _values(mesures: dict) -> dict:
    """Table de substitution : chaque cle du gabarit a sa valeur dans l'artefact."""
    mesure = mesures["mesure"]
    table_v3 = mesures["table_v3"]
    valeurs = {
        "date": mesure["date"],
        "base_commit": mesure["base_commit"],
        "machine": mesure["machine"],
        "image": mesure["image"],
        "kernel": mesure["kernel"],
        "version": mesure["version"],
        "cle_api": mesure["cle_api"],
        "commande": mesure["commande"],
        "timeout_s": str(mesure["timeout_s"]),
        "repertoire": mesure["repertoire"],
        "modules_total": str(mesures["modules_total"]),
        "modules_playables": str(mesures["modules_playables"]),
        "modules_failing": str(mesures["modules_failing"]),
        "total_wall": mesures["total_wall"],
        "parcours_etapes": _parcours_etapes(mesures),
        "pymc_carnets": str(mesures["pymc_carnets"]),
        "cwd_failing_liste": _cwd_failing_liste(mesures),
        "table_v3.lignes_total": str(table_v3["lignes_total"]),
        "table_v3.chemins_perimes": str(table_v3["chemins_perimes"]),
        "table_v3.chemins_existants": str(table_v3["chemins_existants"]),
        "table_playable": _table_playable(mesures),
        "table_failing": _table_failing(mesures),
    }
    return valeurs


def _rendre(gabarit: str, valeurs: dict) -> str:
    """Substitue les placeholders ; un placeholder inconnu ou non resolu leve."""
    def _remplacer(match: re.Match[str]) -> str:
        cle = match.group(1)
        if cle not in valeurs:
            raise KeyError(f"placeholder sans valeur dans l'artefact : {cle}")
        return valeurs[cle]

    rendu = PLACEHOLDER_RE.sub(_remplacer, gabarit)
    restants = PLACEHOLDER_RE.findall(rendu)
    if restants:
        raise KeyError(f"placeholders non resolus : {sorted(set(restants))}")
    return rendu


def render(repo_root: Path) -> str:
    """Rend la page de mesure a partir du gabarit et de l'artefact de mesure."""
    mesures = json.loads((repo_root / MESURES_REL).read_text(encoding="utf-8"))
    gabarit = (repo_root / TEMPLATE_REL).read_text(encoding="utf-8")
    return _rendre(gabarit, _values(mesures))


# --------------------------------------------------------------------------
# La page d'accueil du parcours (pli 3.3)
# --------------------------------------------------------------------------

def _mouvement_de(module: str) -> str:
    """Le mouvement auquel appartient un module.

    Un module qui ne tombe dans aucun mouvement, ou dans deux, est une erreur :
    la page ne range jamais un carnet dans le silence.
    """
    trouves = [cle for cle, prefixes in MOUVEMENTS
               if any(module.startswith(prefixe) for prefixe in prefixes)]
    if len(trouves) != 1:
        raise KeyError(
            "module hors mouvement, ou dans plusieurs : %s (%s)"
            % (module, ", ".join(trouves) or "aucun"))
    return trouves[0]


def _groupes(mesures: dict) -> dict:
    """Les modules jouables, groupes par mouvement, dans l'ordre de la mesure."""
    groupes = {cle: [] for cle, _ in MOUVEMENTS}
    for entry in mesures["playable"]:
        groupes[_mouvement_de(entry["module"])].append(entry)
    vides = [cle for cle, entrees in groupes.items() if not entrees]
    if vides:
        raise KeyError("mouvements sans module : %s" % ", ".join(vides))
    return groupes


def _liste_modules(entrees: list) -> str:
    """Les modules d'un mouvement, separes par des virgules."""
    return ", ".join("`%s`" % entry["module"] for entry in entrees)


def _dossier(path: str) -> str:
    """Le dossier du carnet, relatif a la racine des carnets."""
    return path.rsplit("/", 1)[0] if "/" in path else "."


def _lien_carnet(repo_root: Path, path: str) -> str:
    """Le lien relatif, depuis le dossier de la page d'accueil, vers le carnet.

    Fail-closed : un chemin absent de l'arbre est une erreur, jamais un lien
    mort sur la page publiee.
    """
    if not (repo_root / NOTEBOOKS_REL / path).is_file():
        raise KeyError("chemin de carnet absent de l'arbre : %s" % path)
    profondeur = len(Path(PAGE_OUTPUT_REL).parent.parts)
    return "%s%s/%s" % ("../" * profondeur, NOTEBOOKS_REL, path)


def _url_lancer(repo_root: Path) -> str | None:
    """L'URL du bouton Codespaces, calculee par l'organe des boutons (pli 2.3).

    ``None`` quand le depot n'a pas de devcontainer : l'organe ne pose alors
    aucun bouton, et la page n'en affiche pas.
    """
    if not (repo_root / launch_buttons.CHEMIN_DEVCONTAINER).is_file():
        return None
    return launch_buttons.url_codespaces()


def _badge(repo_root: Path) -> str:
    """Le badge Codespaces de la page ; vide sans devcontainer."""
    url = _url_lancer(repo_root)
    if not url:
        return ""
    return ("[![Ouvrir dans GitHub Codespaces]"
            "(https://github.com/codespaces/badge.svg)](%s){.parcours-cta}" % url)


def _table_modules(mesures: dict, repo_root: Path, url_lancer: str | None) -> str:
    """Le tableau des modules jouables : rang, module, dossier, temps, lancement."""
    lignes = ["| # | Module | Dossier | Temps | Lancer |",
               "|---|---|---|---|---|"]
    for rang, entry in enumerate(mesures["playable"], start=1):
        lien = _lien_carnet(repo_root, entry["path"])
        if url_lancer:
            lancer = "[Codespaces](%s){.btn .btn-primary}" % url_lancer
        else:
            lancer = "—"
        lignes.append("| %d | [%s](%s) | `%s` | %s | %s |" % (
            rang, entry["module"], lien, _dossier(entry["path"]),
            entry["wall"], lancer))
    return "\n".join(lignes)


def _nature_lisible(nature: str) -> str:
    """La nature de l'obstacle, sans le renvoi interne a la page de mesure.

    L'artefact note « (voir obstacle 3) » : ce renvoi vaut pour la page de
    mesure, il pendrait sur la page d'accueil, qui renvoie elle-meme a la
    mesure.
    """
    return re.sub(r"\s*\(voir obstacle[^)]*\)\s*$", "", nature).strip()


def _table_obstacles(mesures: dict) -> str:
    """Les obstacles par nature.

    Les noms des modules en echec ne sont pas rendus : un renommage de carnet
    (il y en a eu en decembre) ne doit pas perimer cette page. Le detail
    module par module est dans la page de mesure.
    """
    natures: list[str] = []
    for entry in mesures["failing"]:
        if entry["nature"] not in natures:
            natures.append(entry["nature"])
    lignes = ["| Nature de l'obstacle | Modules |", "|---|---|"]
    for nature in natures:
        compte = sum(1 for entry in mesures["failing"] if entry["nature"] == nature)
        lignes.append("| %s | %d |" % (_nature_lisible(nature), compte))
    return "\n".join(lignes)


def _branches_niveaux(repo_root: Path) -> list:
    """Les branches du referentiel des niveaux de sortie."""
    donnees = json.loads((repo_root / NIVEAUX_REL).read_text(encoding="utf-8"))
    return donnees["branches"]


def _chaine_prerequis(branches: list, identifiant: str) -> list:
    """La chaine des prerequis d'une strate, de la premiere strate a elle."""
    par_id = {branche["id"]: branche for branche in branches}
    chaine: list[str] = []
    courant: str | None = identifiant
    while courant and courant in par_id and courant not in chaine:
        chaine.insert(0, courant)
        prerequis = par_id[courant].get("prerequisites") or []
        courant = prerequis[0] if prerequis else None
    return chaine


def _niveaux(mesures: dict, repo_root: Path) -> list:
    """Les modules du parcours que le referentiel des niveaux classe.

    Rend une ligne (module, strate, chaine des prerequis de la strate) par
    module classe, dans l'ordre du parcours. Le referentiel ne classe pas
    encore tous les modules : la page n'en deduit aucun niveau pour les
    autres, elle le dit.
    """
    branches = _branches_niveaux(repo_root)
    index: dict[str, str] = {}
    for branche in branches:
        for chemin in branche.get("notebooks", []):
            index[chemin] = branche["id"]
    lignes: list = []
    for entry in mesures["playable"]:
        identifiant = index.get(entry["path"])
        if not identifiant:
            continue
        chaine = _chaine_prerequis(branches, identifiant)
        prerequis = " → ".join(chaine[:-1]) if len(chaine) > 1 else "—"
        lignes.append((entry["module"], identifiant, prerequis))
    return lignes


def _table_niveaux(lignes: list) -> str:
    """Le tableau des modules classes par le referentiel des niveaux."""
    rendu = ["| Module | Strate | Prérequis |", "|---|---|---|"]
    for module, strate, prerequis in lignes:
        rendu.append("| %s | %s | %s |" % (module, strate, prerequis))
    return "\n".join(rendu)


def _reste_niveaux(mesures: dict, classes: int) -> str:
    """La phrase sur les modules que le referentiel ne classe pas encore.

    Elle est ecrite ici, et non dans le gabarit : le nombre change avec le
    referentiel, la phrase ne doit pas dire le contraire de ce qu'il en est.
    """
    restants = len(mesures["playable"]) - classes
    if restants:
        return ("Les %d autres modules du parcours ne sont pas encore classés par "
                "le référentiel : cette page ne leur attribue aucun niveau."
                % restants)
    return "Tous les modules du parcours sont classés par le référentiel."


def _valeurs_page(mesures: dict, repo_root: Path) -> dict:
    """La table de substitution de la page d'accueil."""
    mesure = mesures["mesure"]
    groupes = _groupes(mesures)
    niveaux = _niveaux(mesures, repo_root)
    valeurs = {
        "codespaces.badge": _badge(repo_root),
        "modules.playables": str(mesures["modules_playables"]),
        "modules.total": str(mesures["modules_total"]),
        "modules.failing": str(mesures["modules_failing"]),
        "total.wall": mesures["total_wall"],
        "machine": mesure["machine"],
        "image": mesure["image"],
        "kernel": mesure["kernel"],
        "version": mesure["version"],
        "cle.api": mesure["cle_api"],
        "mesure.date": mesure["date"],
        "base.commit": mesure["base_commit"],
        "pymc.carnets": str(mesures["pymc_carnets"]),
        "cwd.failing.count": str(len(mesures["cwd_failing"])),
        "table.modules": _table_modules(mesures, repo_root, _url_lancer(repo_root)),
        "table.obstacles": _table_obstacles(mesures),
        "table.niveaux": _table_niveaux(niveaux),
        "niveaux.couverts": str(len(niveaux)),
        "niveaux.reste": _reste_niveaux(mesures, len(niveaux)),
    }
    for cle, _ in MOUVEMENTS:
        valeurs["mouvements.%s" % cle] = _liste_modules(groupes[cle])
    return valeurs


def render_page(repo_root: Path) -> str:
    """Rend la page d'accueil du parcours."""
    mesures = json.loads((repo_root / MESURES_REL).read_text(encoding="utf-8"))
    gabarit = (repo_root / PAGE_TEMPLATE_REL).read_text(encoding="utf-8")
    return _rendre(gabarit, _valeurs_page(mesures, repo_root))


def main(argv: list[str] | None = None) -> int:
    parseur = argparse.ArgumentParser(description=__doc__)
    parseur.add_argument("--repo-root", help="racine du depot (detectee par defaut)")
    parseur.add_argument("--check", action="store_true",
                          help="verifie que la page commitee est a jour au lieu de l'ecrire")
    args = parseur.parse_args(argv)

    repo_root = Path(args.repo_root).resolve() if args.repo_root else _repo_root(Path(__file__).resolve().parent)

    try:
        pages = ((OUTPUT_REL, render(repo_root)),
                 (PAGE_OUTPUT_REL, render_page(repo_root)))
    except (KeyError, OSError) as exc:
        print(f"[ROUGE] generation impossible : {exc}")
        return 1

    rc = 0
    for rel, rendu in pages:
        cible = repo_root / rel
        if args.check:
            if not cible.exists():
                print(f"[ROUGE] {rel} est absent : le generateur n'a pas ete joue.")
                rc = 1
                continue
            if cible.read_text(encoding="utf-8") != rendu:
                print(f"[ROUGE] {rel} n'est pas a jour : rejouez "
                      f"python scripts/notebook_tools/build_parcours_phare.py")
                rc = 1
                continue
            print(f"[OK] {rel} est a jour (rejoue du gabarit et de l'artefact de mesure).")
        else:
            cible.write_text(rendu, encoding="utf-8", newline="\n")
            print(f"[OK] {rel} ecrit ({len(rendu)} caracteres).")
    return rc


if __name__ == "__main__":
    sys.exit(main())
