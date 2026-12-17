"""Construit le jeu de donnees derive des legislatives 2024 pour GameTheory-15.

Ce script est l'**unique** source des fichiers consommes par
``cooperative_games/french_politics_data.py`` et par ses tests. Il lit les
**ressources officielles epinglees** (identifiants data.gouv.fr) et n'ecrit
que des **agregats** : aucune donnee nominative n'est conservee.

Ressources officielles utilisees (ministere de l'interieur, licence ``lov2``) :

- ``6682d0c255dcda5df20b1d90`` -- legislatives 2024, resultats definitifs du
  1er tour (circonscriptions : resource ``5163f2e3-1362-4c35-89a0-1934bb74f2d9`` ;
  bureaux de vote : resource ``6813fb28-7ec0-42ff-a528-2bc3d82d7dcd``).
- ``668b4092826ddcf70e9e62cd`` -- legislatives 2024, resultats definitifs du
  2nd tour (circonscriptions : resource ``41ed46cd-77c2-4ecc-b8eb-374aa953ca39`` ;
  bureaux de vote : resource ``ca974f04-cfd9-4da8-8554-4a868a09c6c2``).
- ``666b1337471f4fe2f19f2573`` -- elections europeennes du 9 juin 2024
  (circonscriptions : resource ``ee37cbef-3d2a-4efe-a395-530b85a63038``).

Pourquoi un jeu derive ? Les resultats **officiels** des legislatives ne
separent pas LFI, PS, EELV et PCF : le Nouveau Front populaire presentait une
liste unique par circonscription (nuance ``UG``). La force propre de chaque
parti n'est donc observable qu'aux **europeennes 2024**, ou ces quatre partis
presentaient des listes separees (nuances ``LFI``, ``LUG``, ``LVEC``,
``LCOM``). Le module projette ces scores europeens sur les circonscriptions,
puis simule les sieges de coalition.

La **grille officielle et la lecture des fichiers** vivent dans le module
partage ``scripts/notebook_tools/french_politics_officiel.py`` ; ce script les
**appelle** (il ne les recopie pas) et porte les deux etapes de construction
ainsi que la ligne de commande.

Sorties :

- ``elections_2024.csv`` : une ligne par circonscription legislative (voix par
  bloc au T1 et au T2, force propre de chaque parti du NFP au T1, presence du
  2nd tour, meilleurs adversaires, scores europeens des quatre listes du NFP).
- ``transfert_ecologique.json`` : report T1 -> T2 estime par **inference
  ecologique** (estimateur de Goodman) sur les bureaux de vote apparies, avec
  intervalle de confiance bootstrap par commune.

Usage :
``python scripts/notebook_tools/build_french_politics_dataset.py --data-dir <cache> --out-dir <dossier>``
"""

from __future__ import annotations

import argparse
import csv
import json
import os
import random
import sys
from collections import defaultdict
from pathlib import Path
from typing import Dict, List, Optional, Tuple

sys.path.insert(0, str(Path(__file__).resolve().parent))

from french_politics_officiel import (  # noqa: E402
    COLONNES_CIRC,
    DEPARTEMENTS_CORSE,
    GRAINE_BOOTSTRAP,
    LISTES_EU_NFP,
    NUANCES_HORS_NFP,
    NUANCES_PARTI,
    NUANCE_LISTE_NFP,
    REPLICATIONS_BOOTSTRAP,
    RESSOURCES,
    SEUIL_PARTICIPATION,
    _bloc_de,
    _cle_bv,
    _cle_circ,
    _departement,
    _entier,
    _est_nfp,
    _flux_csv,
    _force_nfp,
    _telecharger,
)


# --------------------------------------------------------------------------- #
#  1. Circonscriptions                                                           #
# --------------------------------------------------------------------------- #


def construire_circonscriptions(data_dir: str, out_path: str) -> Dict[str, int]:
    """Construit ``elections_2024.csv`` ; renvoie des compteurs de controle."""
    chemins = {
        cle: _telecharger(url, os.path.join(data_dir, f"{cle}.csv"))
        for cle, (_, _, url) in RESSOURCES.items()
        if cle.endswith("_circ")
    }

    t1: Dict[str, Dict[str, object]] = {}
    for index, panneaux, ligne in _flux_csv(chemins["t1_circ"]):
        code = _cle_circ(
            ligne[index["Code département"]],
            ligne[index["Code circonscription législative"]],
        )
        candidats = panneaux.candidats(ligne)
        exprimes = _entier(ligne[index["Exprimés"]])
        gauche = sum(voix for nuance, voix, _ in candidats if _bloc_de(nuance) == "gauche")
        hors_nfp = sum(voix for nuance, voix, _ in candidats if nuance in NUANCES_HORS_NFP)
        force = _force_nfp(candidats)
        candidats_hors_nfp = [
            (nuance, voix)
            for nuance, voix, _ in candidats
            if nuance not in NUANCES_PARTI and nuance != NUANCE_LISTE_NFP
        ]
        t1[code] = {
            "code_departement": _departement(ligne[index["Code département"]]),
            "t1_exprimes": exprimes,
            "t1_gauche": gauche,
            "t1_nfp": gauche - hors_nfp,
            "t1_nfp_identifiable": 1 if (gauche - hors_nfp) > 0 else 0,
            "t1_gauche_hors_nfp": hors_nfp,
            "t1_lfi": force["LFI"],
            "t1_ps": force["PS"],
            "t1_eelv": force["EELV"],
            "t1_pcf": force["PCF"],
            "t1_non_gauche": exprimes - gauche,
            "t1_meilleur_hors_nfp": max((voix for _, voix in candidats_hors_nfp), default=0),
            "t1_elu_gauche": sum(
                1 for nuance, _, elu in candidats if elu and _bloc_de(nuance) == "gauche"
            ),
            "t1_elu_nfp": sum(1 for nuance, _, elu in candidats if elu and _est_nfp(nuance)),
            "t1_elu": sum(1 for _, _, elu in candidats if elu),
        }

    t2: Dict[str, Dict[str, object]] = {}
    for index, panneaux, ligne in _flux_csv(chemins["t2_circ"]):
        code = _cle_circ(
            ligne[index["Code département"]],
            ligne[index["Code circonscription législative"]],
        )
        candidats = panneaux.candidats(ligne)
        exprimes = _entier(ligne[index["Exprimés"]])
        gauche = sum(voix for nuance, voix, _ in candidats if _bloc_de(nuance) == "gauche")
        hors_nfp = sum(voix for nuance, voix, _ in candidats if nuance in NUANCES_HORS_NFP)
        non_gauche = [voix for nuance, voix, _ in candidats if _bloc_de(nuance) != "gauche"]
        # Le candidat du NFP au T2 est celui de la liste commune (``UG``) quand
        # elle est presente. Sinon, c'est le candidat d'un parti du NFP qui
        # s'est presente seul (dissidences d'outre-mer : Guadeloupe
        # ``97104``, Martinique ``97203``, Saint-Pierre-et-Miquelon
        # ``97501``). Tout autre candidat -- y compris un parti du NFP
        # presente separement -- est un **adversaire** : c'est lui que la
        # coalition doit depasser, pas la somme des voix de gauche hors NFP.
        liste_presente = [voix for nuance, voix, _ in candidats if nuance == NUANCE_LISTE_NFP]
        if liste_presente:
            candidat_nfp = max(liste_presente)
            adversaires = [
                voix for nuance, voix, _ in candidats if nuance != NUANCE_LISTE_NFP
            ]
        else:
            famille_nfp = [voix for nuance, voix, _ in candidats if _est_nfp(nuance)]
            candidat_nfp = max(famille_nfp, default=0)
            adversaires = [
                voix for nuance, voix, _ in candidats if not _est_nfp(nuance)
            ]
        t2[code] = {
            "t2_exprimes": exprimes,
            "t2_gauche": gauche,
            "t2_gauche_hors_nfp": hors_nfp,
            "t2_meilleur_non_gauche": max(non_gauche, default=0),
            "t2_candidat_nfp": candidat_nfp,
            "t2_meilleur_adverse": max(adversaires, default=0),
            "t2_elu_gauche": sum(
                1 for nuance, _, elu in candidats if elu and _bloc_de(nuance) == "gauche"
            ),
            "t2_elu_nfp": sum(1 for nuance, _, elu in candidats if elu and _est_nfp(nuance)),
            "t2_elu": sum(1 for _, _, elu in candidats if elu),
        }

    eu: Dict[str, Dict[str, int]] = {}
    totaux_eu: Dict[str, int] = defaultdict(int)
    exprimes_eu = 0
    for index, panneaux, ligne in _flux_csv(chemins["eu_circ"]):
        code = _cle_circ(
            ligne[index["Code département"]],
            ligne[index["Code circonscription législative"]],
        )
        par_parti: Dict[str, int] = {}
        for numero in sorted(panneaux.nuance):
            nuance = (ligne[panneaux.nuance[numero]] or "").strip().upper()
            if not nuance:
                continue
            position_voix = panneaux.voix.get(numero)
            voix = _entier(ligne[position_voix]) if position_voix is not None else 0
            if voix <= 0:
                continue
            totaux_eu[nuance] += voix
            for parti, nuance_liste in LISTES_EU_NFP.items():
                if nuance == nuance_liste:
                    par_parti[parti] = par_parti.get(parti, 0) + voix
        exprimes_eu += _entier(ligne[index["Exprimés"]])
        eu[code] = {
            "eu_exprimes": _entier(ligne[index["Exprimés"]]),
            "eu_lfi": par_parti.get("LFI", 0),
            "eu_ps": par_parti.get("PS", 0),
            "eu_eelv": par_parti.get("EELV", 0),
            "eu_pcf": par_parti.get("PCF", 0),
        }

    os.makedirs(os.path.dirname(out_path) or ".", exist_ok=True)
    with open(out_path, "w", encoding="utf-8", newline="") as sortie:
        redacteur = csv.DictWriter(sortie, fieldnames=COLONNES_CIRC, lineterminator="\n")
        redacteur.writeheader()
        for code in sorted(t1):
            enregistrement: Dict[str, object] = {
                "code_circonscription": code,
                "code_departement": t1[code]["code_departement"],
            }
            enregistrement.update({k: v for k, v in t1[code].items() if k != "code_departement"})
            second = t2.get(code)
            if second is None:
                enregistrement.update(
                    {
                        "t2_presents": 0,
                        "t2_exprimes": 0,
                        "t2_gauche": 0,
                        "t2_gauche_hors_nfp": 0,
                        "t2_meilleur_non_gauche": 0,
                        "t2_candidat_nfp": 0,
                        "t2_meilleur_adverse": 0,
                        "t2_elu_gauche": 0,
                        "t2_elu_nfp": 0,
                        "t2_elu": 0,
                    }
                )
            else:
                enregistrement.update({"t2_presents": 1})
                enregistrement.update(second)
            enregistrement.update(
                eu.get(code, {"eu_exprimes": 0, "eu_lfi": 0, "eu_ps": 0, "eu_eelv": 0, "eu_pcf": 0})
            )
            redacteur.writerow(enregistrement)

    return {
        "circonscriptions": len(t1),
        "avec_second_tour": sum(1 for code in t1 if code in t2),
        "avec_scores_europeens": sum(1 for code in t1 if code in eu),
        "circonscriptions_europeennes_seulement": len(set(eu) - set(t1)),
        "exprimes_europeens": exprimes_eu,
        "totaux_listes_europeennes": dict(sorted(totaux_eu.items(), key=lambda kv: -kv[1])),
    }


# --------------------------------------------------------------------------- #
#  2. Inference ecologique du report T1 -> T2                                    #
# --------------------------------------------------------------------------- #


def _sawtooth(part_gauche_t1: float, part_gauche_t2: float) -> Optional[float]:
    """Estimateur de Goodman du report vers la gauche.

    Sur un **electeurat suppose identique** aux deux tours, la part de gauche
    verifie ``s2 = p * s1 + (1 - p) * (1 - s1)`` : la part de gauche au second
    tour est le melange de la part de gauche au premier tour et de la part de
    l'autre bloc. On en tire ``p`` :

    ``p = (s2 + s1 - 1) / (2 s1 - 1)``.

    Cette formule n'est identifiee que si l'on suppose que l'abstention entre
    les deux tours est **aleatoire du point de vue des blocs** (les absents du
    T2 se ressemblent, pour l'appartenance au bloc, a l'ensemble des votants du
    T1). Sans cette hypothese, le couple (report gauche -> gauche, report
    non gauche -> gauche) n'est pas identifie : c'est le resultat classique de
    l'inference ecologique, et c'est ce que la note de limites dit.

    Renvoie ``None`` quand la gauche etait a 50 % au premier tour (le
    denominateur s'annule) : l'estimation n'est pas definie.
    """
    denominateur = 2.0 * part_gauche_t1 - 1.0
    if abs(denominateur) < 1e-9:
        return None
    return (part_gauche_t2 + part_gauche_t1 - 1.0) / denominateur


def _bornes_goodman(part_gauche_t1: float, part_gauche_t2: float) -> Tuple[float, float]:
    """Bornes de Goodman sur la part de gauche stable d'un tour a l'autre.

    Avec ``s1`` et ``s2`` les parts de gauche aux deux tours, la part ``alpha``
    de gauche qui reste gauche est bornee par

    ``max(0, s1 + s2 - 1) <= alpha <= min(s1, s2)``.

    Ces bornes supposent un electeurat commun aux deux tours ; elles ignorent
    donc l'abstention differenciee, ce qui les rend **optimistes** : la
    reelle incertitude du report est au moins aussi large.
    """
    bas = max(0.0, part_gauche_t1 + part_gauche_t2 - 1.0)
    haut = min(part_gauche_t1, part_gauche_t2)
    return bas, haut


def construire_transfert(data_dir: str, out_path: str) -> Dict[str, object]:
    """Estime le report T1 -> T2 par inference ecologique.

    Methode : **estimateur de Goodman** applique aux marges agregees des
    bureaux de vote apparies (deux blocs : ``gauche`` et ``non gauche``,
    grille officielle des nuances). L'incertitude est quantifiee par un
    **bootstrap par commune** : les bureaux d'une meme commune ne sont pas
    independants, et le fichier officiel par bureau de vote ne porte aucune
    colonne circonscription (le regroupement en grappes se fait donc sur la
    commune, la seule unite territoriale disponible).
    """
    chemin_t1 = _telecharger(RESSOURCES["t1_bv"][2], os.path.join(data_dir, "t1_bv.csv"))
    chemin_t2 = _telecharger(RESSOURCES["t2_bv"][2], os.path.join(data_dir, "t2_bv.csv"))

    premiere_legende: Dict[str, Tuple[int, int, int]] = {}
    for index, panneaux, ligne in _flux_csv(chemin_t1):
        cle = _cle_bv(
            ligne[index["Code département"]], ligne[index["Code commune"]], ligne[index["Code BV"]]
        )
        candidats = panneaux.candidats(ligne)
        exprimes = _entier(ligne[index["Exprimés"]])
        bloc_nfp = sum(voix for nuance, voix, _ in candidats if _est_nfp(nuance))
        premiere_legende[cle] = (bloc_nfp, exprimes - bloc_nfp, exprimes)
    print(f"bureaux de vote au T1 : {len(premiere_legende)}", flush=True)

    par_commune: Dict[str, List[int]] = defaultdict(lambda: [0, 0, 0, 0])
    par_commune_hors_corse: Dict[str, List[int]] = defaultdict(lambda: [0, 0, 0, 0])
    apparies = 0
    apparies_corse = 0
    total_t2 = 0
    for index, panneaux, ligne in _flux_csv(chemin_t2):
        cle = _cle_bv(
            ligne[index["Code département"]], ligne[index["Code commune"]], ligne[index["Code BV"]]
        )
        total_t2 += 1
        premier = premiere_legende.get(cle)
        if premier is None:
            continue
        exprimes = _entier(ligne[index["Exprimés"]])
        if exprimes <= 0:
            continue
        gauche1, non_gauche1, exprimes1 = premier
        if exprimes1 <= 0:
            continue
        # Filtre de participation : on ne garde que les bureaux ou les
        # exprimes du T2 representent au moins 80 % de ceux du T1.
        if exprimes < SEUIL_PARTICIPATION * exprimes1:
            continue
        candidats = panneaux.candidats(ligne)
        gauche2 = sum(voix for nuance, voix, _ in candidats if _est_nfp(nuance))
        departement = _departement(ligne[index["Code département"]])
        commune = departement + str(ligne[index["Code commune"]]).strip().rjust(5, "0")
        bloc = par_commune[commune]
        bloc[0] += gauche1
        bloc[1] += non_gauche1
        bloc[2] += gauche2
        bloc[3] += exprimes - gauche2
        apparies += 1
        # Robustesse : en Corse (2A, 2B), le bloc NFP est identifiable au
        # premier tour (chaque partie y garde sa nuance : ``COM``, ``SOC``,
        # ``FI``, ``VEC``), mais aucune liste du NFP n'y est presente au second
        # tour (les duels opposent une liste regionaliste ``REG`` ou la droite
        # a ``RN``, ``ENS`` ou ``DVD``) : les voix du bloc au T2 y sont nulles
        # (``t2_gauche = 0``), ce qui fausse la comparaison des marges. On
        # garde donc une variante hors Corse.
        if departement not in DEPARTEMENTS_CORSE:
            bloc_hc = par_commune_hors_corse[commune]
            bloc_hc[0] += gauche1
            bloc_hc[1] += non_gauche1
            bloc_hc[2] += gauche2
            bloc_hc[3] += exprimes - gauche2
        else:
            apparies_corse += 1
    print(f"bureaux apparies : {apparies} / {total_t2}", flush=True)
    if not apparies:
        raise ValueError("Aucun bureau de vote apparie")

    def _percentile(valeurs: List[float], fraction: float) -> float:
        if not valeurs:
            return float("nan")
        return valeurs[min(len(valeurs) - 1, int(fraction * (len(valeurs) - 1)))]

    def _transfert(grappes: List[List[int]], sel: int) -> Dict[str, object]:
        """Statistiques de report d'un jeu de grappes (communes appariees).

        Le **transfert net mesure** est l'ecart entre la trajectoire observee
        et la trajectoire "sans report" (abstention proportionnelle entre les
        blocs) : c'est la seule quantite de report directement observable, la
        repartition entre "gauche -> droite" et "droite -> gauche" ne l'est pas.

        L'incertitude vient d'un **bootstrap par commune** (cluster bootstrap) :
        les bureaux d'une meme commune ne sont pas independants, et le fichier
        officiel par bureau de vote ne porte aucune colonne circonscription.
        """
        g1 = sum(bloc[0] for bloc in grappes)
        n1 = sum(bloc[1] for bloc in grappes)
        g2 = sum(bloc[2] for bloc in grappes)
        n2 = sum(bloc[3] for bloc in grappes)
        part_t1 = g1 / (g1 + n1)
        part_t2 = g2 / (g2 + n2)
        rho = (g2 + n2) / (g1 + n1)
        net = g2 - rho * g1
        generateur = random.Random(GRAINE_BOOTSTRAP + sel)
        tirages_net: List[float] = []
        tirages_sawtooth: List[float] = []
        for _ in range(REPLICATIONS_BOOTSTRAP):
            tire = generateur.choices(grappes, k=len(grappes))
            ag1 = sum(bloc[0] for bloc in tire)
            an1 = sum(bloc[1] for bloc in tire)
            ag2 = sum(bloc[2] for bloc in tire)
            an2 = sum(bloc[3] for bloc in tire)
            if ag1 + an1 <= 0 or ag2 + an2 <= 0:
                continue
            rho_tire = (ag2 + an2) / (ag1 + an1)
            tirages_net.append((ag2 - rho_tire * ag1) / (ag2 + an2))
            estimation = _sawtooth(ag1 / (ag1 + an1), ag2 / (ag2 + an2))
            if estimation is not None:
                tirages_sawtooth.append(estimation)
        tirages_net.sort()
        tirages_sawtooth.sort()
        return {
            "part_nfp_t1": part_t1,
            "part_nfp_t2": part_t2,
            "participation_t2_sur_t1": rho,
            "transfert_net_votes": net,
            "transfert_net_part_t2": net / (g2 + n2),
            "transfert_net_ic95": [
                _percentile(tirages_net, 0.025),
                _percentile(tirages_net, 0.975),
            ],
            "sawtooth_symetrique": _sawtooth(part_t1, part_t2),
            "sawtooth_ic95": [
                _percentile(tirages_sawtooth, 0.025),
                _percentile(tirages_sawtooth, 0.975),
            ],
        }

    stats = _transfert(list(par_commune.values()), 0)
    stats_hors_corse = _transfert(list(par_commune_hors_corse.values()), 1)
    part_gauche_t1 = float(stats["part_nfp_t1"])
    part_gauche_t2 = float(stats["part_nfp_t2"])
    report = stats["sawtooth_symetrique"]
    bas_bornes, haut_bornes = _bornes_goodman(part_gauche_t1, part_gauche_t2)
    participation = float(stats["participation_t2_sur_t1"])
    transfert_net = float(stats["transfert_net_votes"])
    part_transfert_net = float(stats["transfert_net_part_t2"])
    bas = float(stats["transfert_net_ic95"][0])
    haut = float(stats["transfert_net_ic95"][1])
    sawtooth_ferme = report is not None and 0.0 <= report <= 1.0

    diagnostic: Dict[str, object] = {
        "methode": (
            "inference ecologique sur les bureaux de vote apparies : le report entre blocs n'est "
            "pas identifie, on mesure donc le transfert net et on encadre la part deVotes du bloc "
            "qui reste ; incertitude par bootstrap par commune"
        ),
        "bloc_de_reference": (
            "NFP (liste commune UG incluse) ; la gauche hors NFP (LO, POI, divers gauche, "
            "ecologistes) est comptee dans l'autre bloc"
        ),
        "unite": "bureau de vote (grappes de bootstrap : commune)",
        "bureaux_apparies": apparies,
        "bureaux_t2_total": total_t2,
        "communes_appariees": len(par_commune),
        "filtre_participation": f"exprimes_T2 >= {int(SEUIL_PARTICIPATION * 100)} % des exprimes_T1",
        "part_nfp_t1": part_gauche_t1,
        "part_nfp_t2": part_gauche_t2,
        "participation_t2_sur_t1": participation,
        "transfert_net_votes": transfert_net,
        "transfert_net_part_t2": part_transfert_net,
        "transfert_net_ic95": [bas, haut],
        "sawtooth_symetrique": report,
        "sawtooth_dans_intervalle": sawtooth_ferme,
        "sawtooth_ic95": stats["sawtooth_ic95"],
        "bornes_goodman_part_nfp_stable": [bas_bornes, haut_bornes],
        "bureaux_apparies_corse": apparies_corse,
        "transfert_hors_corse": stats_hors_corse,
        "bootstrap_replications": REPLICATIONS_BOOTSTRAP,
        "graine_bootstrap": GRAINE_BOOTSTRAP,
        "matrice_transfert": None,
        "matrice_transfert_non_identifie": (
            "la matrice de report bloc a bloc n'est pas identifiee par les marges seules : "
            "les marges observees donnent deux equations pour quatre flux (NFP vers NFP, NFP vers "
            "droite, droite vers NFP, droite vers droite) ; l'abstention, elle, n'est pas "
            "identifiable du tout"
        ),
        "limites": [
            "sophisme ecologique : les marges observables ne determinent pas les trajectoires individuelles",
            "elections differentes : les votes du T2 portent sur deux a quatre candidats, ceux du T1 sur plusieurs",
            "participation differente : l'ecart d'exprimes entre les deux tours est filtre a 80 %, pas modelise",
            "le transfert net est mesure, sa decomposition (gauche vers droite / droite vers gauche) ne l'est pas",
            "l'hypothese d'abstention proportionnelle est ce qui permet de lire le transfert net ; elle est forte",
            "les bornes de Goodman supposent un electeurat commun : elles ignorent l'abstention differenciee",
            "en Corse (2A, 2B), aucune liste du NFP n'est presente au second tour (les duels "
            "opposent une liste regionaliste codee REG ou la droite a RN, ENS ou DVD) : les voix "
            "du bloc y sont nulles au second tour, une variante hors Corse est fournie pour "
            "departager",
        ],
    }
    os.makedirs(os.path.dirname(out_path) or ".", exist_ok=True)
    with open(out_path, "w", encoding="utf-8") as sortie:
        json.dump(diagnostic, sortie, indent=2, ensure_ascii=False)
        sortie.write("\n")
    return diagnostic


def main(argv: Optional[List[str]] = None) -> int:
    """Point d'entree en ligne de commande."""
    analyseur = argparse.ArgumentParser(description=__doc__)
    analyseur.add_argument("--data-dir", default=os.path.join(".tmp", "data"), help="cache des fichiers officiels")
    analyseur.add_argument(
        "--out-dir",
        default=os.path.join("MyIA.AI.Notebooks", "GameTheory", "data", "french_politics_2024"),
        help="dossier de sortie",
    )
    arguments = analyseur.parse_args(argv)

    os.makedirs(arguments.out_dir, exist_ok=True)
    compteurs = construire_circonscriptions(
        arguments.data_dir, os.path.join(arguments.out_dir, "elections_2024.csv")
    )
    print(json.dumps(compteurs, indent=2))

    # Totaux nationaux des listes europeennes : c'est la seule mesure ou la
    # force propre de LFI, PS, EELV et PCF est observable.
    totaux = compteurs.pop("totaux_listes_europeennes")
    exprimes = compteurs["exprimes_europeens"]
    nfp = {
        parti: {
            "nuance_liste": nuance,
            "voix": totaux.get(nuance, 0),
            "part": (totaux.get(nuance, 0) / exprimes) if exprimes else 0.0,
        }
        for parti, nuance in LISTES_EU_NFP.items()
    }
    scores = {
        "source": "elections europeennes du 9 juin 2024, ressource officielle par circonscription",
        "exprimes_total": exprimes,
        "listes_nfp": nfp,
        "toutes_listes": totaux,
    }
    with open(os.path.join(arguments.out_dir, "scores_europeens.json"), "w", encoding="utf-8") as sortie:
        json.dump(scores, sortie, indent=2, ensure_ascii=False)
        sortie.write("\n")
    print("scores europeens (NFP) :", json.dumps(nfp, indent=2, ensure_ascii=False))
    diagnostic = construire_transfert(
        arguments.data_dir, os.path.join(arguments.out_dir, "transfert_ecologique.json")
    )
    print(json.dumps(diagnostic["transfert_net_ic95"], indent=2))
    print(
        "transfert net : "
        f"{diagnostic['transfert_net_votes']:.0f} voix "
        f"({diagnostic['transfert_net_part_t2'] * 100:+.2f} % des exprimes du T2), "
        f"IC95 [{diagnostic['transfert_net_ic95'][0] * 100:+.2f} % .. "
        f"{diagnostic['transfert_net_ic95'][1] * 100:+.2f} %]"
    )
    print(
        "part NFP : T1 = "
        f"{diagnostic['part_nfp_t1']:.4f} ; T2 = {diagnostic['part_nfp_t2']:.4f} ; "
        f"participation T2/T1 = {diagnostic['participation_t2_sur_t1']:.4f}"
    )
    print(
        "sawtooth symetrique : "
        f"{diagnostic['sawtooth_symetrique']:.4f} "
        f"(dans [0, 1] ? {diagnostic['sawtooth_dans_intervalle']})"
    )
    return 0


if __name__ == "__main__":
    sys.exit(main())
