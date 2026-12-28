#!/usr/bin/env python3
"""Organe de présence du dispositif d'auto-évaluation (#18207) -- advisory.

Ce qu'il compte
---------------
Le dispositif inséré dans les carnets pilotes de `02-ML-Cours` tient en trois
moments : **avant** (diagnostic de prérequis), **pendant** (vérification),
**après** (transfert). Cet organe compte, carnet par carnet, combien d'appels
`question(...)` portent chacun de ces moments.

Comment les pilotes sont désignés
---------------------------------
Un carnet pilote n'est pas désigné par son **nom de fichier** -- un nom change
à chaque tranche du renommage canonique de `02-ML-Cours` (#27170) -- mais par
son **identifiant stable** `metadata.coursia.id`, invariant par construction
sous le renommage. La liste `PILOTES` porte donc, pour chaque pilote, un
chemin *déclaré* (un indice, jamais une vérité) et l'identifiant stable.

La résolution se fait dans cet ordre :

1. le chemin déclaré s'il existe ET qu'il porte l'identifiant annoncé (ou
   n'en porte aucun) ;
2. le carnet qui porte l'identifiant stable, quel que soit son nom ;
3. le registre des renommages (`rename_ledger_io.read_mapping()`), pour un
   carnet dont l'identifiant a disparu ;
4. absent -- le pilote est signalé, jamais deviné.

Ce qu'il ne juge PAS
--------------------
Il ne dit rien de la qualité pédagogique d'une question : une question mal
posée, ou dont la bonne réponse est fausse, lui est invisible. Il mesure une
**présence**, pas une valeur -- d'où son statut advisory.

Usage
-----
    python scripts/notebook_tools/check_auto_evaluation_presence.py
    python scripts/notebook_tools/check_auto_evaluation_presence.py --json
    python scripts/notebook_tools/check_auto_evaluation_presence.py --strict
    python scripts/notebook_tools/check_auto_evaluation_presence.py --self-test

Sortie : `0` toujours, sauf `--strict` (1 si un carnet pilote ne porte pas les
trois moments) et `--self-test` (1 si la détection elle-même est cassée).
"""

import argparse
import ast
import io
import json
import os
import re
import sys
from typing import Optional

RACINE = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
SERIE = os.path.join(RACINE, "MyIA.AI.Notebooks", "ML", "DataScienceWithAgents")
#: Préfixe des chemins du registre, relatif au dépôt.
SERIE_REL = "MyIA.AI.Notebooks/ML/DataScienceWithAgents"
#: (chemin déclaré, identifiant stable `metadata.coursia.id`)
PILOTES = [
    ("02-ML-Cours/MLC-01-Workflow-ML-Python.ipynb", "nb-0261139801"),
    ("02-ML-Cours/MLC-02-Descente-de-gradient-Python.ipynb", "nb-3d0dfddb34"),
    ("02-ML-Cours/MLC-03-Regression-lineaire-logistique-Python.ipynb", "nb-c378a00a1e"),
    ("02-ML-Cours/MLC-04-Arbres-Forets-Ensembles-Python.ipynb", "nb-4b3c30b3cb"),
    ("02-ML-Cours/MLC-05-Biais-Variance-CV-ROC-Python.ipynb", "nb-e77a463823"),
    ("02-ML-Cours/MLC-06-Clustering-KMeans-PCA-Python.ipynb", "nb-6552d2427c"),
]

MOMENTS = ("avant", "pendant", "apres")
IMPORT = re.compile(r"from\s+auto_evaluation\s+import\s+question")
#: Le bloc `metadata` d'un carnet est écrit après `cells` : l'identifiant stable
#: est donc vers la FIN du fichier. Lire les derniers octets suffit et évite
#: de parser 17 Mio de JSON pour un simple nom de fichier.
TAILLE_QUEUE = 32768
#: `metadata.coursia.id` -- le petit objet tient sur une ligne.
ID_COURSIA = re.compile(r'"coursia"\s*:\s*\{[^{}]*?"id"\s*:\s*"([^"]+)"')


def _source(cell):
    src = cell.get("source", "")
    return src if isinstance(src, str) else "".join(src)


def moments_appeles(texte):
    """Moments des appels `question(...)` d'une cellule, par analyse AST.

    Un motif textuel a ete essaye d'abord et s'est revele faux : `moment=` arrive
    apres l'explication, donc au-dela de toute fenetre fixe, et tous les appels
    tombaient dans le moment par defaut. L'AST ne fenetre rien.
    """
    try:
        arbre = ast.parse(texte)
    except SyntaxError:
        return []
    trouves = []
    for noeud in ast.walk(arbre):
        if (isinstance(noeud, ast.Call) and isinstance(noeud.func, ast.Name)
                and noeud.func.id == "question"):
            moment = "pendant"
            for mot in noeud.keywords:
                if mot.arg == "moment" and isinstance(mot.value, ast.Constant):
                    moment = mot.value.value
            trouves.append(moment)
    return trouves


def identifiant_coursia(chemin: str) -> Optional[str]:
    """L'identifiant stable `metadata.coursia.id` d'un carnet, ou `None`.

    Lecture de la QUEUE du fichier : le bloc `metadata` suit `cells`.
    """
    try:
        with open(chemin, "rb") as f:
            f.seek(0, os.SEEK_END)
            taille = f.tell()
            f.seek(max(0, taille - TAILLE_QUEUE))
            queue = f.read().decode("utf-8", "replace")
    except OSError:
        return None
    trouve = ID_COURSIA.search(queue)
    return trouve.group(1) if trouve else None


def trouver_par_identifiant(identifiant: str, racine: Optional[str] = None) -> Optional[str]:
    """Le carnet de la série qui porte cet identifiant stable, ou `None`.

    Le nom du fichier est indifférent : c'est le point de l'exercice.
    """
    base = racine or SERIE
    for chemin in sorted(_carnets_de(base)):
        if identifiant_coursia(chemin) == identifiant:
            return chemin
    return None


def _carnets_de(base: str) -> list[str]:
    """Les carnets `.ipynb` sous `base`, récursivement, triés par nom."""
    found = []
    for dossier, _, fichiers in os.walk(base):
        for nom in fichiers:
            if nom.endswith(".ipynb"):
                found.append(os.path.join(dossier, nom))
    return sorted(found)


def _vers_serie(chemin: str) -> Optional[str]:
    """Un chemin du registre rendu relatif à la série, ou `None` s'il en sort.

    Le registre travaille en chemins relatifs au dépôt ; les chemins déclarés
    le sont par rapport à la série. Un carnet qui quitte la série n'est pas
    un pilote de cette série : il est laissé hors de la table.
    """
    prefixe = SERIE_REL + "/"
    if chemin.startswith(prefixe):
        return chemin[len(prefixe):]
    return None


def mapping_registre() -> dict[str, str]:
    """Table `ancien -> nouveau` des renommages de la série (vide si absent).

    Le registre est la seule porte d'entrée de lecture (`rename_ledger_io`) :
    il porte le fichier gelé puis un fichier par déplacement, dernier gagnant.
    """
    dossier = os.path.dirname(os.path.abspath(__file__))
    if dossier not in sys.path:
        sys.path.insert(0, dossier)
    try:
        from nommage.rename_ledger_io import read_mapping
        table = read_mapping(RACINE)
    except Exception:
        return {}
    convertie = {}
    for ancien, nouveau in table.items():
        depart = _vers_serie(ancien)
        arrivee = _vers_serie(nouveau)
        if depart is not None and arrivee is not None:
            convertie[depart] = arrivee
    return convertie


def resoudre_par_registre(declare: str, mapping: Optional[dict[str, str]] = None,
                           racine: Optional[str] = None) -> Optional[str]:
    """Le chemin du pilote selon le registre des renommages, ou `None`.

    Un renommage suivi d'un autre s'enchaîne jusqu'au point fixe ; une boucle
    (A->B->A) s'arrête sur le chemin déjà vu.
    """
    table = mapping_registre() if mapping is None else mapping
    if not table:
        return None
    courant = declare
    vus: set[str] = set()
    while courant in table and courant not in vus:
        vus.add(courant)
        courant = table[courant]
    if courant == declare:
        return None
    cible = os.path.join(racine or SERIE, courant.replace("/", os.sep))
    return cible if os.path.exists(cible) else None


def resoudre_pilote(declare: str, identifiant: str,
                    racine: Optional[str] = None,
                    mapping: Optional[dict[str, str]] = None) -> tuple[Optional[str], str]:
    """Le carnet d'un pilote déclaré, et le motif de la résolution.

    Renvoie `(chemin_absolu, motif)` ; le chemin est `None` si le pilote n'a
    pas été trouvé. Le motif nomme la voie qui a tranché -- il n'est jamais
    deviné.
    """
    base = racine or SERIE
    direct = os.path.join(base, declare.replace("/", os.sep))
    if os.path.exists(direct):
        porte = identifiant_coursia(direct)
        if porte is None or porte == identifiant:
            return direct, "chemin déclaré"
    par_id = trouver_par_identifiant(identifiant, racine=base)
    if par_id is not None:
        return par_id, "identifiant stable"
    par_registre = resoudre_par_registre(declare, mapping, base)
    if par_registre is not None:
        return par_registre, "registre des renommages"
    return None, "absent"


def lire_carnet(chemin):
    """Rend {moment: nombre d'appels} et la présence de l'import du dispositif."""
    with io.open(chemin, encoding="utf-8") as f:
        carnet = json.load(f)
    comptes = {m: 0 for m in MOMENTS}
    dispositif = False
    for cellule in carnet.get("cells", []):
        if cellule.get("cell_type") != "code":
            continue
        texte = _source(cellule)
        if IMPORT.search(texte):
            dispositif = True
        for moment in moments_appeles(texte):
            if moment in comptes:
                comptes[moment] += 1
    return comptes, dispositif


def bilan(carnets):
    """Liste de verdicts par carnet : les trois moments sont-ils présents ?"""
    resultats = []
    for chemin in carnets:
        absolu = chemin
        normalise = chemin.replace("\\", "/")
        if not os.path.isabs(absolu) and "MyIA.AI.Notebooks" not in normalise.split("/"):
            absolu = os.path.join(SERIE, chemin)
        try:
            relatif = os.path.relpath(absolu, RACINE).replace("\\", "/")
        except ValueError:  # chemin sur un autre lecteur (self-test en dossier temporaire)
            relatif = absolu.replace("\\", "/")
        if not os.path.exists(absolu):
            resultats.append({"carnet": relatif, "present": False, "motif": "fichier absent"})
            continue
        comptes, dispositif = lire_carnet(absolu)
        manquants = [m for m in MOMENTS if comptes[m] == 0]
        resultats.append({
            "carnet": relatif,
            "present": not manquants and dispositif,
            "dispositif": dispositif,
            "comptes": comptes,
            "manquants": manquants,
        })
    return resultats


def afficher(resultats):
    largeur = max(len(r["carnet"]) for r in resultats)
    for r in resultats:
        if not r["present"] and r.get("motif"):
            print(f"  ABSENT  {r['carnet']:<{largeur}}  {r['motif']}")
            continue
        c = r["comptes"]
        marque = "OK     " if r["present"] else "INCOMPLET"
        detail = f"avant={c['avant']} pendant={c['pendant']} apres={c['apres']}"
        if not r["dispositif"]:
            detail += " import=absent"
        if r["manquants"]:
            detail += " manquants=" + ",".join(r["manquants"])
        if r.get("resolution"):
            detail += f" [résolu par {r['resolution']}]"
        print(f"  {marque} {r['carnet']:<{largeur}}  {detail}")
    complets = sum(1 for r in resultats if r["present"])
    print(f"\n{complets}/{len(resultats)} carnet(s) pilote(s) portent les trois moments.")


def _ecrire_carnet(chemin: str, identifiant: str) -> None:
    """Écrit un carnet minimal portant l'identifiant stable annoncé."""
    with io.open(chemin, "w", encoding="utf-8") as f:
        json.dump({"cells": [], "metadata": {"coursia": {"id": identifiant}}}, f)


def self_test():
    """La détection se valide par ses faux négatifs : on lui donne un carnet qui
    porte les trois moments, puis un carnet auquel on retire le transfert.

    Un second jeu de cas valide la **résolution** : un pilote dont le chemin
    déclaré a disparu se retrouve par son identifiant stable, sans que la
    liste des pilotes soit éditée.
    """
    import tempfile

    def cellule(moment):
        # Disposition réelle : l'explication (longue) précède `moment=`, ce qui a
        # fait échouer la première détection à fenêtre fixe. L'auto-test doit la
        # reproduire, sinon il valide un motif que les carnets ne portent pas.
        return {"cell_type": "code", "source": (
            'question(\n    "Q ?",\n    choix=["a", "b"],\n    bonne="A",\n'
            '    explication="' + "x" * 600 + '",\n'
            f'    moment="{moment}",\n)\n'
        )}

    complet = {"cells": [
        {"cell_type": "code", "source": "from auto_evaluation import question\n"},
        cellule("avant"), cellule("pendant"), cellule("apres"),
    ]}
    incomplet = {"cells": [
        {"cell_type": "code", "source": "from auto_evaluation import question\n"},
        cellule("avant"), cellule("pendant"), cellule("pendant"),
    ]}
    sans_import = {"cells": [cellule("avant"), cellule("pendant"), cellule("apres")]}

    echecs = []
    with tempfile.TemporaryDirectory() as tmp:
        for nom, carnet, attendu in (
            ("complet", complet, True),
            ("incomplet", incomplet, False),
            ("sans_import", sans_import, False),
        ):
            chemin = os.path.join(tmp, nom + ".ipynb")
            with io.open(chemin, "w", encoding="utf-8") as f:
                json.dump(carnet, f)
            verdict = bilan([chemin])[0]["present"]
            if verdict != attendu:
                echecs.append(f"{nom} : present={verdict} (attendu {attendu})")

        # Cas « chemin renommé » : le chemin déclaré n'existe plus, le carnet
        # porte un autre nom -- il se retrouve par son identifiant stable.
        serie = os.path.join(tmp, "serie")
        os.makedirs(serie)
        renomme = os.path.join(serie, "MLC-99-Nouveau-Nom.ipynb")
        _ecrire_carnet(renomme, "nb-test-0001")
        trouve, motif = resoudre_pilote(
            "02-ML-Cours/ancien-nom.ipynb", "nb-test-0001", racine=serie, mapping={})
        if trouve != renomme:
            echecs.append(f"resolution par identifiant : trouve={trouve} (attendu {renomme})")
        if motif != "identifiant stable":
            echecs.append(f"motif de resolution : {motif} (attendu 'identifiant stable')")

        # Cas « identifiant inconnu » : aucun carnet ne porte cet identifiant,
        # le pilote est signalé absent -- jamais deviné.
        introuvable, motif_absent = resoudre_pilote(
            "02-ML-Cours/absent.ipynb", "nb-test-9999", racine=serie, mapping={})
        if introuvable is not None:
            echecs.append(f"resolution inexistante : trouve={introuvable} (attendu None)")
        if motif_absent != "absent":
            echecs.append(f"motif d'absence : {motif_absent} (attendu 'absent')")

    if echecs:
        print("SELF-TEST ECHEC : " + " ; ".join(echecs))
        return 1
    print("SELF-TEST OK : 3 carnets synthétiques jugés correctement, "
          "2 cas de résolution de pilote vérifiés.")
    return 0


def main():
    parseur = argparse.ArgumentParser(description=__doc__,
                                      formatter_class=argparse.RawDescriptionHelpFormatter)
    parseur.add_argument("carnets", nargs="*", default=None,
                         help="carnets à vérifier (défaut : les six pilotes de 02-ML-Cours)")
    parseur.add_argument("--json", action="store_true", help="verdict machine")
    parseur.add_argument("--strict", action="store_true",
                         help="exit 1 si un carnet pilote ne porte pas les trois moments")
    parseur.add_argument("--self-test", action="store_true",
                         help="vérifie la détection sur des carnets synthétiques")
    args = parseur.parse_args()

    if args.self_test:
        return self_test()

    if args.carnets:
        cibles = [(c, c, "chemin déclaré") for c in args.carnets]
    else:
        cibles = []
        for declare, identifiant in PILOTES:
            chemin, motif = resoudre_pilote(declare, identifiant)
            cibles.append((chemin, declare, motif))

    resultats = []
    for chemin, declare, motif in cibles:
        if chemin is None:
            resultats.append({
                "carnet": declare,
                "present": False,
                "motif": "pilote introuvable (ni chemin, ni identifiant, ni registre)",
                "declare": declare,
                "resolution": motif,
            })
            continue
        verdict = bilan([chemin])[0]
        verdict["declare"] = declare
        verdict["resolution"] = motif
        resultats.append(verdict)

    if args.json:
        print(json.dumps(resultats, ensure_ascii=False, indent=1))
    else:
        afficher(resultats)
    if args.strict and any(not r["present"] for r in resultats):
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
