"""Genere la page de mesure du parcours phare (issue #27553, pli 3.2).

La page `docs/reference/parcours-phare.md` porte des mesures (temps de mur par
carnet, compte de modules jouables, caminhos perimes). Le garde `prose-counts`
refuse un compteur quantitatif dans la prose manuelle : les donnees quantitatives
sont tenues par un outil, pas par une page ecrite a la main.

Ce generateur est cet outil. Il assemble le gabarit
`docs/reference/parcours-phare.md.tmpl` et l'artefact de mesure
`docs/reference/parcours-phare-mesures.json` (releve du Codespace du 01/01/2027,
transcrit depuis les journaux joints a l'issue). La page produite porte l'en-tete
« fichier genere — ne pas editer a la main » : le garde l'accepte alors, parce que
ses chiffres sont recalculables.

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

TEMPLATE_REL = "docs/reference/parcours-phare.md.tmpl"
MESURES_REL = "docs/reference/parcours-phare-mesures.json"
OUTPUT_REL = "docs/reference/parcours-phare.md"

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
    premiere = ", ".join(noms[:coupure - 1]) + " et " + noms[coupure - 1]
    return premiere + "\n" + ", ".join(noms[coupure:])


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


def render(repo_root: Path) -> str:
    """Rend la page a partir du gabarit et de l'artefact de mesure."""
    mesures = json.loads((repo_root / MESURES_REL).read_text(encoding="utf-8"))
    gabarit = (repo_root / TEMPLATE_REL).read_text(encoding="utf-8")
    valeurs = _values(mesures)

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


def main(argv: list[str] | None = None) -> int:
    parseur = argparse.ArgumentParser(description=__doc__)
    parseur.add_argument("--repo-root", help="racine du depot (detectee par defaut)")
    parseur.add_argument("--check", action="store_true",
                          help="verifie que la page commitee est a jour au lieu de l'ecrire")
    args = parseur.parse_args(argv)

    repo_root = Path(args.repo_root).resolve() if args.repo_root else _repo_root(Path(__file__).resolve().parent)
    cible = repo_root / OUTPUT_REL
    rendu = render(repo_root)

    if args.check:
        if not cible.exists():
            print(f"[ROUGE] {OUTPUT_REL} est absent : le generateur n'a pas ete joue.")
            return 1
        actuel = cible.read_text(encoding="utf-8")
        if actuel != rendu:
            print(f"[ROUGE] {OUTPUT_REL} n'est pas a jour : rejouez "
                  f"python scripts/notebook_tools/build_parcours_phare.py")
            return 1
        print(f"[OK] {OUTPUT_REL} est a jour (rejoue du gabarit et de l'artefact de mesure).")
        return 0

    cible.write_text(rendu, encoding="utf-8", newline="\n")
    print(f"[OK] {OUTPUT_REL} ecrit ({len(rendu)} caracteres).")
    return 0


if __name__ == "__main__":
    sys.exit(main())
