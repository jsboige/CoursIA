"""Grille officielle et lecture des fichiers officiels -- donnees 2024.

Ce module porte la **grille des nuances officielles** et les **primitives de
lecture** des ressources ``data.gouv.fr`` (telechargement, lecture en flux des
CSV a colonnes positionnelles, normalisation des cles de circonscription et de
bureau de vote, force propre d'un parti).

Il est le **module partage** du generateur
``scripts/notebook_tools/build_french_politics_dataset.py`` : la grille et la
lecture des fichiers officiels n'ont pas de raison d'etre dupliquees, et le
generateur lui-meme (construction desAgregats, inference ecologique du
report, point d'entree en ligne de commande) les **appelle** plutot que de
les recopier.

Aucune donnee n'est ecrite ici : ce module lit, normalise et compte.
"""

from __future__ import annotations

import csv
import os
import urllib.request
from typing import Dict, Iterator, List, Optional, Sequence, Tuple


# --------------------------------------------------------------------------- #
#  Grille officielle des nuances individuelles (elections legislatoriales 2024) #
# --------------------------------------------------------------------------- #
# Source : circulaire du Ministere de l'Interieur, annexe 1, "Grille des
# nuances individuelles - elections legislatoriales 2024".

GRILLE_NUANCES: Dict[str, str] = {
    "EXG": "gauche",   # Extreme gauche (LO, POI) : hors NFP
    "COM": "gauche",   # PCF
    "FI": "gauche",    # LFI
    "SOC": "gauche",   # PS
    "RDG": "gauche",   # PRG (Place d'Abidjan, allie PS)
    "VEC": "gauche",   # Les Ecologistes (EELV)
    "DVG": "gauche",   # Divers gauche : hors NFP
    "UG": "gauche",    # Union de la gauche (liste commune NFP)
    "ECO": "gauche",   # Ecologiste : hors NFP
    "REG": "centre",   # Regionalistes
    "DIV": "centre",   # Divers
    "REN": "centre",   # Renaissance
    "MDM": "centre",   # Modem
    "HOR": "centre",   # Horizons
    "ENS": "centre",   # Ensemble
    "DVC": "centre",   # Divers centre
    "UDI": "droite",   # UDI
    "LR": "droite",    # LR
    "DVD": "droite",   # Divers droite
    "DSV": "droite",   # Droite souverainiste
    "RN": "droite",    # RN
    "REC": "droite",   # Reconquete
    "UXD": "droite",   # Union de l'extreme droite
    "EXD": "droite",   # Extreme droite
}

#: Nuances des quatre partis du NFP quand ils se presentent **seuls** (hors
#: liste commune ``UG``). ``RDG`` (PRG, allee PS) est compte avec le PS.
NUANCES_PARTI: Dict[str, str] = {
    "FI": "LFI",
    "SOC": "PS",
    "RDG": "PS",
    "VEC": "EELV",
    "COM": "PCF",
}

#: Nuance de la **liste commune** du NFP.
NUANCE_LISTE_NFP = "UG"

#: Nuances de gauche qui ne relevent pas du NFP : elles ne sont pas reparties
#: entre LFI/PS/EELV/PCF, elles restent un bloc concurrent.
NUANCES_HORS_NFP = ("EXG", "DVG", "ECO")

#: Nuances du **bloc NFP** (liste commune ``UG`` incluse). C'est ce bloc qui
#: sert de reference a l'inference ecologique : il correspond a la coalition
#: etudiee, la gauche hors NFP (LO, POI, divers gauche, ecologistes) est
#: comptee dans l'autre bloc.
NUANCES_NFP = ("UG", "FI", "SOC", "RDG", "VEC", "COM")

#: Listes europeennes 2024 des quatre partis du NFP (code de nuance officiel).
LISTES_EU_NFP: Dict[str, str] = {
    "LFI": "LFI",    # LFI - Union populaire
    "PS": "LUG",     # Reveililler l'Europe
    "EELV": "LVEC",  # Europe Ecologie
    "PCF": "LCOM",   # Gauche unie pour le monde du travail
}

PARTIS_NFP = ("LFI", "PS", "EELV", "PCF")

RESSOURCES = {
    "t1_circ": (
        "6682d0c255dcda5df20b1d90",
        "5163f2e3-1362-4c35-89a0-1934bb74f2d9",
        "https://static.data.gouv.fr/resources/elections-legislatives-des-30-juin-et-7-juillet-2024-resultats-definitifs-du-1er-tour/20240710-171413/resultats-definitifs-par-circonscriptions-legislatives.csv",
    ),
    "t2_circ": (
        "668b4092826ddcf70e9e62cd",
        "41ed46cd-77c2-4ecc-b8eb-374aa953ca39",
        "https://static.data.gouv.fr/resources/elections-legislatives-des-30-juin-et-7-juillet-2024-resultats-definitifs-du-2nd-tour/20240710-170728/resultats-definitifs-par-circonscription.csv",
    ),
    "eu_circ": (
        "666b1337471f4fe2f19f2573",
        "ee37cbef-3d2a-4efe-a395-530b85a63028",
        "https://static.data.gouv.fr/resources/resultats-des-elections-europeennes-du-9-juin-2024/20240613-154902/resultats-definitifs-par-circonscription.csv",
    ),
    "t1_bv": (
        "6682d0c255dcda5df20b1d90",
        "6813fb28-7ec0-42ff-a528-2bc3d82d7dcd",
        "https://static.data.gouv.fr/resources/elections-legislatives-des-30-juin-et-7-juillet-2024-resultats-definitifs-du-1er-tour/20240710-171445/resultats-definitifs-par-bureau-de-vote.csv",
    ),
    "t2_bv": (
        "668b4092826ddcf70e9e62cd",
        "ca974f04-cfd9-4da8-8554-4a868a09c6c2",
        "https://static.data.gouv.fr/resources/elections-legislatives-des-30-juin-et-7-juillet-2024-resultats-definitifs-du-2nd-tour/20240710-170658/resultats-definitifs-par-bureau-de-vote.csv",
    ),
}

COLONNES_CIRC = [
    "code_circonscription",
    "code_departement",
    "t1_exprimes",
    "t1_gauche",
    "t1_nfp",
    "t1_nfp_identifiable",
    "t1_gauche_hors_nfp",
    "t1_lfi",
    "t1_ps",
    "t1_eelv",
    "t1_pcf",
    "t1_non_gauche",
    "t1_meilleur_hors_nfp",
    "t1_elu_gauche",
    "t1_elu_nfp",
    "t1_elu",
    "t2_presents",
    "t2_exprimes",
    "t2_gauche",
    "t2_gauche_hors_nfp",
    "t2_meilleur_non_gauche",
    "t2_candidat_nfp",
    "t2_meilleur_adverse",
    "t2_elu_gauche",
    "t2_elu_nfp",
    "t2_elu",
    "eu_exprimes",
    "eu_lfi",
    "eu_ps",
    "eu_eelv",
    "eu_pcf",
]

#: Graine du bootstrap (reproductibilite).
GRAINE_BOOTSTRAP = 20261204

#: Nombre de replications du bootstrap par commune.
REPLICATIONS_BOOTSTRAP = 200

#: Part de la participation du T1 que le T2 doit atteindre pour qu'un bureau
#: de vote soit apparie (filtre d'ecart de participation).
SEUIL_PARTICIPATION = 0.8

#: Departements corses. Le bloc NFP y est identifiable au **premier** tour --
#: chaque parti y conserve sa propre nuance (``COM``, ``SOC``, ``FI``,
#: ``VEC``) -- mais **aucune liste du NFP n'est presente au second tour** :
#: les duels opposent une liste regionaliste (``REG``) ou la droite a ``RN``,
#: ``ENS`` ou ``DVD``, si bien que les voix du bloc au second tour sont nulles
#: dans la grille officielle (``t2_gauche = 0``). La comparaison des marges
#: T1 -> T2 y est donc inexploitable : une variante de robustesse du transfert
#: est calculee hors Corse.
DEPARTEMENTS_CORSE = ("2A", "2B")


# --------------------------------------------------------------------------- #
#  Lecture des fichiers officiels                                                #
# --------------------------------------------------------------------------- #


class Panneaux:
    """Index positionnel des panneaux de candidats ou de listes d'une ligne CSV.

    Les ressources officielles ont une colonne par candidat (``Nuance candidat
    N`` / ``Voix N`` / ``Elu N``) ou par liste (``Nuance liste N`` / ``Voix N`` /
    ``Sieges N``). On indexe les positions plutot que les noms : le CSV est lu
    en flux, pour ne pas charger 38 Mo de bureaux de vote en memoire.
    """

    def __init__(self, entete: Sequence[str]) -> None:
        self.nuance: Dict[int, int] = {}
        self.voix: Dict[int, int] = {}
        self.elu: Dict[int, int] = {}
        self.sieges: Dict[int, int] = {}
        for position, colonne in enumerate(entete):
            for suffixe in ("Nuance candidat ", "Nuance liste "):
                if colonne.startswith(suffixe):
                    numero = colonne[len(suffixe):].strip()
                    if numero.isdigit():
                        self.nuance[int(numero)] = position
                    break
            for suffixe, cible in (
                ("Voix ", self.voix),
                ("Elu ", self.elu),
                ("Sièges ", self.sieges),
            ):
                if colonne.startswith(suffixe):
                    numero = colonne[len(suffixe):].strip()
                    if numero.isdigit() and int(numero) in self.nuance:
                        cible[int(numero)] = position
                    break

    def candidats(self, ligne: Sequence[str]) -> List[Tuple[str, int, bool]]:
        """Retourne la liste (nuance, voix, elu) des panneaux non vides."""
        sortie: List[Tuple[str, int, bool]] = []
        for numero in sorted(self.nuance):
            position = self.nuance[numero]
            nuance = (ligne[position] or "").strip().upper()
            if not nuance:
                continue
            position_voix = self.voix.get(numero)
            voix = _entier(ligne[position_voix]) if position_voix is not None else 0
            if voix <= 0:
                continue
            position_elu = self.elu.get(numero)
            elu = _est_elu(ligne[position_elu]) if position_elu is not None else False
            sortie.append((nuance, voix, elu))
        return sortie


def _telecharger(url: str, chemin: str) -> str:
    """Telecharge l'URL si le cache est absent ; renvoie le chemin local."""
    if os.path.exists(chemin):
        return chemin
    os.makedirs(os.path.dirname(chemin) or ".", exist_ok=True)
    print(f"telechargement {url}", flush=True)
    with urllib.request.urlopen(url, timeout=900) as reponse:
        donnees = reponse.read()
    with open(chemin, "wb") as sortie:
        sortie.write(donnees)
    return chemin


def _entier(valeur: Optional[str]) -> int:
    """Lit un entier francais ("1 234", "12,5" -> 12) ; 0 si illisible."""
    if valeur is None:
        return 0
    texte = str(valeur).strip()
    for espace in (" ", " ", " "):
        texte = texte.replace(espace, "")
    if not texte:
        return 0
    try:
        return int(float(texte.replace(",", ".")))
    except ValueError:
        return 0


def _est_elu(valeur: Optional[str]) -> bool:
    """Vrai si la colonne ``Elu`` marque le candidat elu."""
    if valeur is None:
        return False
    texte = str(valeur).strip().lower()
    return texte.startswith("élu") or texte.startswith("elu")


def _departement(code: str) -> str:
    """Normalise un code departement sur deux chiffres ("1" -> "01")."""
    texte = str(code).strip().upper()
    if texte.isdigit():
        return f"{int(texte):02d}"
    return texte


def _cle_circ(departement: str, circonscription: str) -> str:
    """Cle de circonscription normalisee : ``01`` + ``101`` -> ``0101``."""
    return _departement(departement) + str(circonscription).strip().upper()[-2:]


def _cle_bv(departement: str, commune: str, bureau: str) -> str:
    """Cle de bureau de vote normalisee : le T1 et le T2 n'emploient pas les
    memes formats (``1001``/``1`` au T1, ``01001``/``0001`` au T2)."""
    code_commune = str(commune).strip().upper()
    if code_commune.isdigit():
        code_commune = code_commune.rjust(5, "0")
    else:
        code_commune = code_commune[-5:].rjust(5, "0")
    code_bureau = str(bureau).strip().upper()
    if code_bureau.isdigit():
        code_bureau = code_bureau.rjust(4, "0")
    return _departement(departement) + code_commune + code_bureau


def _flux_csv(chemin: str) -> Iterator[Tuple[Dict[str, int], Panneaux, List[str]]]:
    """Lit un CSV semicolon en flux ; renvoie (index, panneaux, ligne)."""
    with open(chemin, "r", encoding="utf-8-sig", newline="") as handle:
        lecteur = csv.reader(handle, delimiter=";")
        entete = next(lecteur)
        index = {nom: position for position, nom in enumerate(entete)}
        panneaux = Panneaux(entete)
        for ligne in lecteur:
            yield index, panneaux, ligne


def _bloc_de(nuance: str) -> str:
    """Bloc d'une nuance, d'apres la grille officielle."""
    return GRILLE_NUANCES.get(nuance.strip().upper(), "autres")


def _est_nfp(nuance: str) -> bool:
    """Vrai si la nuance appartient au bloc NFP (liste commune incluse)."""
    return nuance.strip().upper() in NUANCES_NFP


def _force_nfp(candidats: Sequence[Tuple[str, int, bool]]) -> Dict[str, int]:
    """Force propre de chaque parti du NFP au T1 (mesuree quand ils sont seuls).

    La liste commune (``UG``) n'est **pas** repartie ici : sa repartition
    entre les quatre partis est une projection fondee sur les scores
    europeens, faite par le module consommateur.
    """
    force = {parti: 0 for parti in PARTIS_NFP}
    for nuance, voix, _ in candidats:
        parti = NUANCES_PARTI.get(nuance)
        if parti:
            force[parti] += voix
    return force
