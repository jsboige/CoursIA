"""Les deux livres de preuves de la lecture L576 (#14238, tranche 7).

Module NEUF extrait de ``scripts/ci/measure_branch_cleanup_l576.py`` : la
lecture y est nee a 857 lignes, pour un plafond de 800 sur les scripts neufs
(``scripts/tests/test_script_size_ratchet.py``, #26364). Ce qui a demenage est
ce que la lecture **ecrit**, et rien d'autre (deplace sans changement de
comportement, contrats inchanges) :

- le manifeste de branches (``docs/reference/branch-cleanup-manifest.tsv.gz``,
  gzip deterministe) : lecture, reecriture, cles, versement de la NOTE ;
- le JSON des verdicts (``docs/reference/branch-cleanup-manifest.verdicts.json``)
  : noms canoniques des jetons, ligne compacte, bloc d'une lecture, versement.

La mesure, les ancres et le jeton restent dans l'organe, qui reste
``scripts/ci/measure_branch_cleanup_l576.py`` ; les tests passent par lui
(``scripts/tests/test_measure_branch_cleanup_l576.py``).

Module de bibliotheque : pas de ``main``, pas d'argument.
"""
from __future__ import annotations

import gzip
import json
from pathlib import Path

# ------------------------------------------------------- JSON des verdicts

# noms canoniques : un jeton ecrit ``<nom>_<date>_<tranche>``, et ``vanished``
# porte en plus ``_attrition``
NOMS_JETONS = ("keep", "delivered", "superseded", "arbitration_pending", "vanished")


def nom_du_jeton(jeton_ecrit: str) -> str:
    for nom in NOMS_JETONS:
        if jeton_ecrit == nom or jeton_ecrit.startswith(nom + "_"):
            return nom
    return jeton_ecrit


def ligne_verdict(m: dict) -> dict:
    """Une ligne mesuree, au format compact du JSON de verdicts."""
    return {
        "branch": m["branch"],
        "sha": m["sha"],
        "ancetre_de_main": bool(m.get("a1_ancetre")),
        "commits_ahead": m.get("commits_ahead"),
        "files_changed": m.get("files_changed"),
        "added": m.get("lignes_totales"),
        "deleted": m.get("lignes_supprimees"),
        "on_main_ratio": m.get("on_main_ratio"),
        "sujets_presents": m.get("sujets_presents"),
        "sujets_absents": m.get("sujets_absents"),
        "sur_remote": m.get("sur_remote"),
        "prs": [{"numero": p.get("numero"), "state": p.get("state"),
                 "base_ref": p.get("base_ref"),
                 "merge_sur_main": p.get("merge_sur_main")}
                for p in (m.get("prs") or [])],
        "verdict": nom_du_jeton(m["verdict"]),
        "note": m["preuve"],
    }


def bloc_verdicts(document: dict, *, lane: str, population: str) -> dict:
    """Le bloc d'une lecture pour ``branch-cleanup-manifest.verdicts.json``."""
    mesures = document["branches"]
    compte: dict[str, int] = {}
    for m in mesures:
        k = nom_du_jeton(m["verdict"])
        compte[k] = compte.get(k, 0) + 1
    return {
        "_doc": (
            "Preuve chiffree d une lecture L576 du manifeste de branches "
            "(issue #14238), faite par scripts/ci/measure_branch_cleanup_l576.py. "
            "Champs numeriques : added / deleted = lignes significatives ajoutees / "
            "supprimees par la branche contre sa base de merge ; on_main_ratio = part "
            "des ajouts deja sur main, compte LIGNE ENTIERE EGALE (indentation "
            "ignoree), ou, pour une branche qui ne fait que supprimer, part des "
            "suppressions deja faites ; sujets_* = ancre 4b (sujet egal sur main, ou "
            "suivi du suffixe de squash (#N)) ; prs = les PR des ancres 2 et 3, avec "
            "merge_sur_main = preuve que leur commit de fusion est ancetre de main ; "
            "note = la preuve versee au manifeste. Fail-CLOSED : arbitration_pending "
            "documente un delta mesure non livre, il n autorise aucune suppression."),
        "_measured_at": document["_mesure_le"],
        "_measured_against": document["_main"],
        "_lane": lane,
        "_organe": "scripts/ci/measure_branch_cleanup_l576.py",
        "_filtre_note": document["_filtre_note"],
        "_population": population,
        "_seuils": document["_seuils"],
        "compte": compte,
        "branches": [ligne_verdict(m) for m in mesures],
    }


def verser_verdicts(chemin: Path, bloc: str, contenu: dict) -> str:
    """Cree ou remplace la cle ``bloc`` du JSON de verdicts ; renvoie ce qu'il a fait.

    Le reste du fichier reste byte-identique, a une condition verifiee : le
    fichier survit tel quel a un aller-retour ``json`` (indentation 2). Sinon
    l'ecriture est refusee -- reecrire tout un fichier de preuves pour un bloc
    n'est pas un versement.
    """
    document: object = {}
    if chemin.exists():
        brut = chemin.read_text(encoding="utf-8")
        if brut.strip():
            document = json.loads(brut)
        if json.dumps(document, ensure_ascii=False, indent=2) + "\n" != brut:
            raise RuntimeError(
                f"{chemin.name} n est pas au format canonique (indentation 2) : "
                "versement refuse, le reste du fichier serait reecrit")
    if not isinstance(document, dict):
        raise RuntimeError(f"{chemin.name} n est pas un objet JSON : versement refuse")
    action = "remplace" if bloc in document else "cree"
    document[bloc] = contenu
    chemin.write_text(json.dumps(document, ensure_ascii=False, indent=2) + "\n",
                      encoding="utf-8", newline="\n")
    return action


# ------------------------------------------------------------------- manifeste


def lire_manifeste(chemin: Path) -> tuple[bytes, list[bytes], bool]:
    """(entete, lignes de donnees, saut de ligne final) du manifeste gzip."""
    with gzip.open(chemin, "rb") as f:
        brut = f.read()
    fin = brut.endswith(b"\n")
    lignes = brut.split(b"\n")
    if fin:
        lignes = lignes[:-1]
    return lignes[0], [x for x in lignes[1:] if x], fin


def ecrire_manifeste(chemin: Path, entete: bytes, lignes: list[bytes],
                     fin: bool = True) -> None:
    """Reecrit le manifeste de facon deterministe (pas de date ni de nom)."""
    brut = b"\n".join([entete, *lignes]) + (b"\n" if fin else b"")
    with open(chemin, "wb") as f:
        with gzip.GzipFile(fileobj=f, mode="wb", mtime=0) as g:
            g.write(brut)


def cles(lignes: list[bytes]) -> list[tuple[bytes, bytes]]:
    return [tuple(x.split(b"\t")[:2]) for x in lignes]


def verser(lignes: list[bytes], jetons: dict[tuple[str, str], tuple[str, str]]
           ) -> tuple[list[bytes], dict[str, int]]:
    """Remplace la NOTE (colonne 6) des lignes mesurees, et rien d'autre.

    Les colonnes 1 a 5 restent byte-identiques -- c'est la regle d'une passe
    sur les notes (README du manifeste) : le sha est l'ancre de restauration.
    """
    sorties: list[bytes] = []
    stats = {"remplacees": 0, "intactes": 0, "sans_ligne": 0}
    vues: set[tuple[str, str]] = set()
    for ligne in lignes:
        colonnes = ligne.split(b"\t")
        cle = None
        if len(colonnes) == 6:
            cle = (colonnes[0].decode("utf-8", "replace"),
                   colonnes[1].decode("ascii", "replace"))
        if cle is not None and cle in jetons:
            nom, preuve = jetons[cle]
            colonnes[5] = f"{nom} -- {preuve}".encode("utf-8")
            sorties.append(b"\t".join(colonnes))
            stats["remplacees"] += 1
            vues.add(cle)
        else:
            sorties.append(ligne)
            stats["intactes"] += 1
    stats["sans_ligne"] = len(set(jetons) - vues)
    return sorties, stats
