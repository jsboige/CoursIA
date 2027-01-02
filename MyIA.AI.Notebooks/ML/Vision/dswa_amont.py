"""dswa_amont.py -- lectures ancrees des sorties d'amont de la serie Vision (04).

Module partage par CV-05, CV-05b, CV-05d (issue #32352) et CV-06c (issue #32994).

Pourquoi un module partage
---------------------------
Les trois carnets lisaient leurs rangees d'amont dans les sorties commitees des
carnets precedents. Les fonctions de lecture etaient dupliquees (deux fois
`sorties_committees`, deux fois `lignes_effectives`), les motifs de lecture des
rangees CV-05 / CV-05b etaient recopi, les chemins etaient relatifs au repertoire
courant, et un echec de lecture levait `AttributeError` / `TypeError` sans nommer
le carnet amont ni le geste attendu. Ce module definit UNE SEULE FOIS :

* `sorties_committees(carnet, cellule=None)` -- texte des sorties des cellules
  code d'un carnet ; avec `cellule`, seules les sorties de la cellule portant
  cet identifiant sont renvoyees (lecture ancree) ;
* `lignes_effectives(carnet)` -- lignes de code effectives d'un carnet ;
* `mesure_amont(...)` / `mesures_amont(...)` -- lectures ancrees qui echouent
  avec un message nommant le carnet amont et le geste attendu.

Ancrage
-------
Une valeur n'est lue que dans la cellule qui la produit, identifiee par son
identifiant de cellule (stable d'une execution a l'autre : Papermill conserve
les identifiants). Une ligne ajoutee ailleurs dans le carnet amont ne peut donc
pas deplacer la mesure mesuree. Inversement, deux occurrences de la meme mesure
dans la cellule ancree sont signalees "en double", distinctement de
"introuvables".

Une ancre peut declarer la forme attendue de sa cellule : le journal
d'entrainement du CV-04 doit porter une ligne par epoque du budget canonique.
Une cellule tronquee (execution interrompue) est alors signalee au lieu d'etre
lue comme une mesure complete -- retenant la derniere occurrence d'un journal
tronque donnerait un budget faux, sans aucune erreur.

Chemins
-------
Les carnets amont sont resolus depuis ce module, jamais depuis le repertoire
courant : la lecture ne depend donc pas du dossier d'execution du carnet.
"""

from __future__ import annotations

import json
import re
from pathlib import Path

SERIE = Path(__file__).resolve().parent

# --------------------------------------------------------------------------
# Ancres : identifiant de la cellule qui produit chaque valeur amont.
#
# Les identifiants de cellule sont conserves d'une execution a l'autre
# (Papermill les preserve), donc une ancre designe toujours la meme sortie.
# Un carnet amont reecrit (identifiants regeneres) fait echouer la lecture avec
# un message explicite, au lieu de lire une valeur au hasard.
# --------------------------------------------------------------------------
C44_PARAMS = "7576661b"    # "AnchorNet : 74,717 parametres, sortie objectness 5184"
C44_VOC = "8a8c5740"       # "mAP@0.5 ... : VOC07 11-point 0.853 | VOC10 all-point 0.914"
C44_EPOQUES = "175357eb"   # "epoque N : loss ... (T s)", une ligne par epoque
C44_SPLIT = "dfe2fb0c"     # "train: (2000, 1, 96, 96) | val: (400, 1, 96, 96) ..."
C45_TABLEAU = "3984d42c"   # tableau comparatif du CV-05 (une ligne par modele)
C45B_TABLEAU = "c21a4af1"  # tableau comparatif du CV-05b (une ligne par modele)
C46B_ANCRE = "80ec4bd7"    # ancre CV-06c : recall/confiance apres collage du patch dans CV-06b

# Budget canonique du CV-04 : `EPOCHS = 12` dans sa source (temoin de test
# `test_le_budget_attendu_suit_la_source_du_44`), donc douze lignes de journal.
# Le module ne lit pas la source du carnet amont : il attend cette forme, et
# signale toute cellule qui ne la porte pas.
C44_EPOQUES_ATTENDUES = 12

# Motifs de lecture des rangees des tableaux amont : definis UNE SEULE FOIS pour
# la serie, et utilises tels quels par CV-05b et CV-05d.
MOTIF_LIGNE_45 = re.compile(
    r"^(faster-rcnn|retinanet|fcos)\s+([\d,]+)\s+([\d.]+)\s+([\d.]+)\s+"
    r"([\d.]+)\s+(\d+) img x (\d+) ep en (\d+) s\s*$", re.M)
MOTIF_LIGNE_45B = re.compile(
    r"^CV-05b (\S+)\s+([\d,]+)\s+([\d.]+)\s+([\d.]+)\s+([\d.]+)\s+"
    r"([\d.]+)\s+(\d+) x (\d+) en (\d+) s\s+(\d+)\s*$", re.M)


class ErreurLectureAmont(RuntimeError):
    """Une lecture d'amont a echoue : le message nomme le carnet et le geste."""


# Forme attendue d'une ligne de journal d'entrainement : "epoque N : loss L (T s)".
_MOTIF_EPOQUE = re.compile(r"^epoque\s+(\d+) : loss\s+([\d.]+)\s+\(\s*(\d+) s\)",
                            re.M)
# Toute mention d'epoque, meme incomplete (execution interrompue en cours de ligne).
_MOTIF_EPOQUE_LIGNE = re.compile(r"^epoque\s+(\d+)", re.M)


def _valider_journal_4_4(texte: str, chemin: Path) -> None:
    """Verifie que le journal ancre du CV-04 porte le budget canonique complet.

    Le journal est lu par `mesure_amont(..., dernier=True)`, qui retient la
    derniere occurrence : sans cette garde, un journal tronque (execution
    interrompue) se lirait comme un budget complet, sans erreur. Les trois
    verifications portent sur la forme, pas sur la valeur :

    * chaque ligne d'epoque est complete (duree presente) ;
    * le journal porte une ligne par epoque du budget canonique ;
    * les epoques sont contigues, de 0 a N-1.
    """
    occurrences = list(_MOTIF_EPOQUE.finditer(texte))
    lignes = list(_MOTIF_EPOQUE_LIGNE.finditer(texte))
    if len(lignes) != len(occurrences):
        raise ErreurLectureAmont(
            f"journal d'entrainement AnchorNet incomplet dans les sorties de "
            f"{chemin.name} : {len(lignes) - len(occurrences)} ligne(s) d'epoque "
            f"sans duree -- re-executer {chemin.name} (le journal doit porter "
            f"une ligne complete par epoque)")
    if len(occurrences) != C44_EPOQUES_ATTENDUES:
        raise ErreurLectureAmont(
            f"journal d'entrainement AnchorNet tronque dans les sorties de "
            f"{chemin.name} : {len(occurrences)} epoque(s) au lieu de "
            f"{C44_EPOQUES_ATTENDUES} -- re-executer {chemin.name} (budget "
            f"canonique du CV-04 : 2000 img x {C44_EPOQUES_ATTENDUES} ep)")
    indices = [int(occurrence.group(1)) for occurrence in occurrences]
    if indices != list(range(C44_EPOQUES_ATTENDUES)):
        raise ErreurLectureAmont(
            f"journal d'entrainement AnchorNet discontinu dans les sorties de "
            f"{chemin.name} : epoques {indices} au lieu de "
            f"{list(range(C44_EPOQUES_ATTENDUES))} -- re-executer {chemin.name}")


# Ancre -> verificateur de forme de la cellule ancree (voir `sorties_committees`).
VALIDATEURS_ANCRES = {C44_EPOQUES: _valider_journal_4_4}


def chemin_carnet(carnet: str | Path) -> Path:
    """Chemin d'un carnet amont, resolu sans dependre du repertoire courant.

    Un nom relatif est resolu depuis le dossier de la serie ; un chemin absolu
    est accepte tel quel (utile pour les lectures de test).
    """
    chemin = Path(carnet)
    return chemin if chemin.is_absolute() else SERIE / chemin


def _notebook(carnet: str | Path) -> dict:
    """Contenu JSON d'un carnet amont, lu depuis son chemin resolu."""
    chemin = chemin_carnet(carnet)
    if not chemin.is_file():
        raise ErreurLectureAmont(
            f"carnet amont introuvable : {chemin.name} ({chemin}) -- "
            f"verifier que la serie Vision est complete sur ce poste")
    return json.loads(chemin.read_text(encoding="utf-8"))


def _sorties(cellule: dict) -> str:
    """Texte des sorties (stream, text/plain) d'une cellule de carnet."""
    morceaux = []
    for sortie in cellule.get("outputs", []):
        if sortie.get("output_type") == "stream":
            morceaux.append("".join(sortie["text"]))
        elif "text/plain" in sortie.get("data", {}):
            morceaux.append("".join(sortie["data"]["text/plain"]))
    return "\n".join(morceaux)


def sorties_committees(carnet: str | Path, cellule: str | None = None) -> str:
    """Texte des sorties des cellules code d'un carnet commite.

    Avec `cellule` (identifiant de cellule), seules les sorties de cette
    cellule sont renvoyees : la lecture est alors ancree sur la cellule qui
    produit la valeur. Sans `cellule`, toutes les cellules code sont relues.

    Une ancre dont la forme attendue est declaree (`VALIDATEURS_ANCRES`) est
    verifiee avant d'etre renvoyee : une cellule tronquee est signalee, pas lue.
    """
    chemin = chemin_carnet(carnet)
    notebook = _notebook(chemin)
    morceaux = []
    for cell in notebook["cells"]:
        if cell["cell_type"] != "code":
            continue
        if cellule is not None and cell.get("id") != cellule:
            continue
        texte = _sorties(cell)
        if texte:
            morceaux.append(texte)
    if cellule is not None and not morceaux:
        raise ErreurLectureAmont(
            f"sorties de la cellule {cellule} introuvables dans {chemin.name} "
            f"-- executer {chemin.name} d'abord, ou mettre a jour l'ancre de "
            f"lecture dans dswa_amont.py")
    texte = "\n".join(morceaux)
    validateur = VALIDATEURS_ANCRES.get(cellule) if cellule is not None else None
    if validateur is not None:
        validateur(texte, chemin)
    return texte


def lignes_effectives(carnet: str | Path) -> int:
    """Lignes non vides, hors commentaires, des cellules code d'un carnet."""
    notebook = _notebook(carnet)
    return sum(1 for cell in notebook["cells"] if cell["cell_type"] == "code"
               for ligne in "".join(cell["source"]).splitlines()
               if ligne.strip() and not ligne.strip().startswith("#"))


def mesure_amont(texte: str, motif: str, mesure: str, carnet: str | Path,
                 dernier: bool = False) -> re.Match:
    """Mesure lue dans le texte ancre d'une cellule amont.

    - aucune occurrence : erreur "introuvables", nommant le carnet amont et le
      geste attendu ;
    - plusieurs occurrences : erreur "en double" (une mesure en double n'est
      pas une mesure introuvable) ;
    - `dernier` : on retient la derniere occurrence, pour les mesures cumulatives
      (le dernier "epoque N : ... (T s)" d'un entrainement).
    """
    occurrences = list(re.finditer(motif, texte, re.M))
    if not occurrences:
        raise ErreurLectureAmont(
            f"{mesure} introuvables dans les sorties de {Path(carnet).name} "
            f"-- executer {Path(carnet).name} d'abord")
    if len(occurrences) > 1 and not dernier:
        raise ErreurLectureAmont(
            f"{mesure} en double dans les sorties de {Path(carnet).name} "
            f"({len(occurrences)} occurrences) -- lever l'ambiguite en amont")
    return occurrences[-1]


def mesures_amont(texte: str, motif: re.Pattern, mesure: str, carnet: str | Path,
                  modeles: tuple[str, ...]) -> dict[str, re.Match]:
    """Rangees d'un tableau amont, une par modele attendu.

    Un modele absent est signale "introuvables" (avec le carnet amont et le
    geste attendu) ; un modele present deux fois est signale "en double".
    """
    trouvees: dict[str, list[re.Match]] = {}
    for occurrence in motif.finditer(texte):
        trouvees.setdefault(occurrence.group(1), []).append(occurrence)
    manquants = [nom for nom in modeles if nom not in trouvees]
    if manquants:
        raise ErreurLectureAmont(
            f"{mesure} introuvables dans les sorties de {Path(carnet).name} "
            f"({', '.join(manquants)}) -- executer {Path(carnet).name} d'abord")
    doublons = [nom for nom in modeles if len(trouvees[nom]) > 1]
    if doublons:
        raise ErreurLectureAmont(
            f"{mesure} en double dans les sorties de {Path(carnet).name} "
            f"({', '.join(doublons)}) -- lever l'ambiguite en amont")
    return {nom: trouvees[nom][0] for nom in modeles}
