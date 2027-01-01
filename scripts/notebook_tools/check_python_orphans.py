"""Detecte les modules Python d'une serie qu'aucun carnet ne rend visible.

Epic de reference : **#29031** (enfant de #14468), reserve posee sur la PR
#29000 -- « existe-t-il, pour Python, l'equivalent de l'instrument Lean qui
detecte un fichier que rien ne construit et que rien n'importe ? ».

L'INSTRUMENT LEAN, ET CE QUI NE SE TRANSPLATE PAS
-------------------------------------------------
`scripts/lean/check_lean_orphans.py` (#19015) mesure un fichier `.lean` que
rien ne compile : il parse les `lean_lib` des lakefiles, reunit les globs,
et signale tout fichier non couvert -- en ajoutant l'atteignabilite par
import (un fichier absent des globs mais importe par un fichier qui EST dans
les globs n'est pas orphelin).

Il ne s'etend pas tel quel au Python, pour deux raisons distinctes :

1. il parse une construction **Lake** (`lean_lib`, `globs`, `roots`) qui n'a
   pas d'equivalent Python ;
2. le probleme qu'il regle n'a pas d'equivalent direct : en Lean, un fichier
   non compile est *construit sans etre vu* -- un vert CI qui ne compile
   rien. En Python, un module non importe n'est pas « compile sans etre
   vu », il est **invisible** au lecteur : personne ne le voit, et le
   repository porte un code que personne ne decouvre.

LA CLASSE MESUREE
-----------------
Un module `.py` de la serie (`MyIA.AI.Notebooks/**`) qu'**aucun carnet ne
rend visible** : ni import direct, ni import TRANSITIF (via un module
lui-meme expose), ni atteint par l'outillage du depot.

La distinction est portee par l'organe lui-meme, parce qu'un simple
drapeau « aucun carnet ne m'importe » est un faux positif massif :

| Classe            | Definition                                        | Attendu |
|-------------------|---------------------------------------------------|---------|
| **Code de support** | `scripts/**`, `**/_archive/**`, fixtures, generateurs de pages derivees, outillage du depot | **exclu** de l'alerte |
| **Code de fond**   | module de serie atteint par un TEST seulement     | **alerte** : le code existe, il est verifie, mais aucun lecteur ne le voit |
| **Code expose**    | module atteint par au moins un carnet             | conforme (controle negatif) |

Le code de fond et le code non couvert sont DEUX alerts, de gravites
differentes : le premier est verifie mais invisible, le second n'est ni
vu ni verifie.

LA REGLE 7 -- LES INSTRUMENTS DECLARES (#29128)
------------------------------------------------
Un instrument de protocole pre-enregistre n'est, par construction, jamais
importe par un carnet : ses resultats sont publies hors carnet (ticket,
document de la serie) et sa suite de tests est le seul consommateur. Le
signaler comme orphelin est alors un faux positif. La serie le declare
elle-meme, dans un fichier `ORPHELINS-DECLARES.yaml` place dans son
dossier : chaque entree porte une RAISON (obligatoire) et, si elle existe,
un ANCRAGE -- le fichier du depot qui la fonde. L'ancrage disparait, la
declaration est annulee et le module redevient un signalement : la
declaration ne peut pas outliver sa preuve. Le rapport nomme les
instruments declares et les declarations refusees : rien n'est masque.

LA COUCHE DE DECISION (#26364, tranche T7)
------------------------------------------
L'organe fait deux choses : LIRE le depot, et DECIDER ce qui est orphelin.
La seconde est sortie dans `scripts/notebook_tools/python_orphans_analyse.py`
: un module PUR, qui ne parle ni au reseau, ni au disque, ni a l'horloge, ni
a git, ni au journal. Il recoit des sources DEJA LUES et rend le verdict ;
l'organe garde la lecture du depot, le rapport et les effets.

Les REGLES DE RESOLUTION et le PERIMETRE des exclusions sont ecrits la ou
ils sont appliques : dans le module de decision.

MODE
----
- audit du stock : rapport trie, exit 0 ;
- `--strict` : le rapport devient une garde bloquante (exit 1).

POLITIQUE DE CABLAGE (advisory d'abord)
-----------------------------------------
L'organe est cable en **advisory nocturne**
(`.github/workflows/python-orphans-advisory.yml`) : le job sort TOUJOURS en
exit 0 et se contente de signer des warnings. Le mode `--strict` n'est PAS
branche -- comme pour `check_lean_orphans.py`, le passage en strict suppose
une phase de remission MESUREE : on constate d'abord la dette reelle sur
`main`, puis sa remise a zero, et seulement ensuite un job strict par job.

Mesure sur `main` au 28/11 : 2 257 carnets lus, 760 modules a l'univers,
245 exposes, 23 de support, **508 orphelins** (122 de fond, 386 non
couverts). La classe mesuree est SUBSTANTIELLE : ce ne sont pas des
modules de support.

Usage
-----
    python scripts/notebook_tools/check_python_orphans.py
    python scripts/notebook_tools/check_python_orphans.py --json
    python scripts/notebook_tools/check_python_orphans.py --series GameTheory
    python scripts/notebook_tools/check_python_orphans.py --strict
"""

from __future__ import annotations

import argparse
import json
import os
import subprocess
import sys
from pathlib import Path

import yaml

if __package__:
    from . import python_orphans_analyse as analyse
    from .dependances.python_orphans_imports import _imports_de_sources, _sources_du_carnet
else:
    import python_orphans_analyse as analyse
    from dependances.python_orphans_imports import _imports_de_sources, _sources_du_carnet

#: La surface publique de l'organe : la mesure et la commande. Le symbole
#: `_imports_de_sources` reste EXPOSE (il est defini dans
#: `dependances/python_orphans_imports.py`) parce que les suites de l'organe le lisent
#: depuis ici : le contrat de `check_python_orphans` ne change pas.
__all__ = ["analyser", "main"]


def _fichiers_suivis(racine: Path) -> list[str]:
    """Les fichiers SUIVIS du depot, en chemins POSIX relatifs a la racine.

    `git ls-files` est la source : un fichier local non suivi n'est pas de
    la matiere du depot, et la mesure ne doit pas dependre de l'etat local
    de la machine. Repli sur l'arbre du disque si git n'est pas disponible.
    """
    try:
        out = subprocess.run(
            ["git", "-C", str(racine), "ls-files", "-z"],
            capture_output=True, text=True, encoding="utf-8", errors="replace",
            timeout=300,
        )
        if out.returncode == 0:
            return [f for f in out.stdout.split("\0") if f]
    except (OSError, subprocess.SubprocessError):
        pass
    fichiers: list[str] = []
    for dirpath, dirnames, filenames in os.walk(racine):
        dirnames[:] = [d for d in dirnames if d not in (".git", "__pycache__")]
        for nom in filenames:
            try:
                rel = Path(dirpath, nom).relative_to(racine)
            except ValueError:
                continue
            fichiers.append(rel.as_posix())
    return sorted(fichiers)


def _lire_source(racine: Path, chemin: str) -> str:
    """Le texte d'un fichier du depot, ou la chaine vide s'il est illisible.

    Un fichier que l'on ne peut pas lire est traite comme un fichier vide :
    le module de decision ne voit alors ni import, ni chargement.
    """
    try:
        return (racine / chemin).read_text(encoding="utf-8", errors="replace")
    except OSError:
        return ""


def _declarations(racine: Path, fichiers: list[str]
                  ) -> tuple[dict[str, dict[str, str]], list[dict[str, str]]]:
    """Regle 7 : les instruments DECLARES par les series (#29128).

    Chaque serie peut declarer, dans un fichier `ORPHELINS-DECLARES.yaml`
    place dans son dossier, les modules dont l'invisibilite au carnet est
    VOULUE : un instrument de protocole dont les resultats sont publies hors
    carnet. La declaration porte une RAISON (obligatoire) et, si elle existe,
    un ANCRAGE -- un fichier du depot qui la fonde ; si l'ancrage disparait,
    la declaration est ANNULEE et le module redevient un signalement.

    Rendent : (declarations honorees, declarations refusees). Une
    declaration sans raison n'est jamais honoree : le module reste orphelin.
    """
    honorees: dict[str, dict[str, str]] = {}
    refusees: list[dict[str, str]] = []
    for chemin in sorted(f for f in fichiers
                         if f.endswith(analyse.DECLARATIONS_NOM)):
        brut = _lire_source(racine, chemin)
        try:
            manifeste = yaml.safe_load(brut) or {}
        except yaml.YAMLError:
            refusees.append({"manifeste": chemin, "module": "",
                              "motif": "manifeste illisible (YAML)"})
            continue
        entrees = manifeste.get("declarations") or []
        if not isinstance(entrees, list):
            refusees.append({"manifeste": chemin, "module": "",
                              "motif": "champ `declarations` mal forme"})
            continue
        for entree in entrees:
            if not isinstance(entree, dict):
                refusees.append({"manifeste": chemin, "module": "",
                                  "motif": "entree mal formee"})
                continue
            module = str(entree.get("module") or "").strip()
            raison = str(entree.get("raison") or "").strip()
            ancrage = str(entree.get("ancrage") or "").strip()
            if not module or not raison:
                refusees.append({
                    "manifeste": chemin, "module": module,
                    "motif": "declaration sans module ou sans raison"})
                continue
            if ancrage and not (racine / ancrage).exists():
                refusees.append({
                    "manifeste": chemin, "module": module,
                    "motif": f"ancrage absent du depot : {ancrage}"})
                continue
            honorees[module] = {"raison": raison, "ancrage": ancrage,
                                "manifeste": chemin}
    return honorees, refusees


def analyser(racine: Path, series: str | None = None) -> dict:
    """La mesure : le depot est lu ici, la decision est dans le module pur.

    L'organe fait ce que le module de decision ne peut pas faire : LIRE. Il
    tire la liste des fichiers SUIVIS, lit les sources que le module demande
    (`analyse.Index.sources_requises()`) et les carnets, puis rend le
    rapport. Le module pur ne recoit que des sources deja lues.
    """
    fichiers = _fichiers_suivis(racine)
    index = analyse.Index(fichiers, series)
    sources = {chemin: _lire_source(racine, chemin)
               for chemin in index.sources_requises()}
    carnets = [analyse.Carnet(chemin, _sources_du_carnet(racine / chemin))
               for chemin in index.carnets]
    declarations, refusees = _declarations(racine, fichiers)
    rapport = analyse.analyser(index, sources, carnets, declarations)
    return {"racine": str(racine), **rapport,
            "declarations_refusees": refusees}


def _texte(rapport: dict, top: int) -> str:
    lignes = [
        "check_python_orphans -- modules Python qu'aucun carnet ne rend visible",
        "",
        f"carnets lus           : {rapport['carnets_lus']}"
        + (f"  ({len(rapport['carnets_illisibles'])} illisibles)"
           if rapport["carnets_illisibles"] else ""),
        f"modules de l'univers  : {rapport['modules_univers']}",
        f"modules exposes      : {rapport['modules_exposes']}",
        f"modules de support    : {rapport['modules_support_exclus']} (exclus)",
        f"instruments declares  : {len(rapport['instruments_declares'])}"
        f" (regle 7, declares par la serie)",
        f"declarations refusees : {len(rapport['declarations_refusees'])}",
        f"declarations perimees : {len(rapport['declarations_perimees'])}",
        f"ORPHELINS              : {rapport['orphelins_total']}",
        "",
    ]
    for titre, liste in (
        ("code de fond (atteint par un test, vu par personne)",
         rapport["orphelins_fond"]),
        ("code non couvert (ni vu, ni verifie)",
         rapport["orphelins_non_couverts"]),
    ):
        lignes.append(f"{titre} : {len(liste)}")
        for chemin in liste[:top]:
            lignes.append(f"  - {chemin}")
        if len(liste) > top:
            lignes.append(f"  ... et {len(liste) - top} autres")
        lignes.append("")
    return "\n".join(lignes)


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(
        description="Modules Python d'une serie qu'aucun carnet ne rend visible",
    )
    ap.add_argument("--root", default=".", help="racine du depot")
    ap.add_argument("--json", action="store_true", help="rapport JSON")
    ap.add_argument("--series", default=None,
                    help="restreindre a une serie (ex. GameTheory)")
    ap.add_argument("--top", type=int, default=30,
                    help="nombre de modules listes dans le rapport texte")
    ap.add_argument("--strict", action="store_true",
                    help="le rapport devient une garde bloquante (exit 1)")
    args = ap.parse_args(argv)

    racine = Path(args.root).resolve()
    rapport = analyser(racine, args.series)

    if args.json:
        print(json.dumps(rapport, ensure_ascii=False, indent=2))
    else:
        print(_texte(rapport, args.top))

    if args.strict and rapport["orphelins_total"]:
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
