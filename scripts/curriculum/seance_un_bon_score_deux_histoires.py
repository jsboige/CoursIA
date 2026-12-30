"""Chiffres de la séance « Un bon score, deux histoires » (#35767).

Tout ce que la fiche de l'enseignant et la feuille étudiante affichent est
recalculé ici, par la lane qui écrit la séance. Aucun chiffre n'est recopié
d'une autre fiche : les quatre blocs ci-dessous sont les quatre Hoppings.

1. Les jeux 2×2 : 576 tableaux ordonnés, 144 classes après renommage des
   actions, 78 classes après échange des joueurs, et la répartition du nombre
   d'équilibres purs dans chacune de ces trois collections.
2. Les deux tableaux sans légende : le corpus de 24 paires et 8 lecteurs, les
   deux expériences, les quatre cases (texte A / texte B) et la domination de A
   sur B paire par paire.
3. Les trois joueurs de Wheeler : l'égalité exacte des lois de réponses et le
   cas des trois reprises compatibles {a, b}, {b, c}, {a, c}.
4. Le banc de Čech d'ICT-15d : le tableau ordre × fenêtre et les témoins (colonnes
   de bruit indépendant, fenêtres mélangées séparément, une grandeur mesurée
   trois fois).

Usage :
    python scripts/curriculum/seance_un_bon_score_deux_histoires.py
    python scripts/curriculum/seance_un_bon_score_deux_histoires.py --section 2x2
"""

from __future__ import annotations

import argparse
import json
import os
from collections import Counter
from fractions import Fraction
from itertools import permutations, product
from pathlib import Path
from typing import Dict, List, Tuple
from collections.abc import Iterable, Sequence

RACINE = Path(__file__).resolve().parents[2]
CARNET_CECH = (
    RACINE
    / "MyIA.AI.Notebooks"
    / "IIT"
    / "ICT-Series"
    / "ICT-11-Capstone-PhiFK"
    / "ICT-15d-CechObstruction-Python.ipynb"
)

# --------------------------------------------------------------------------- #
#  1. Les jeux 2×2                                                          #
# --------------------------------------------------------------------------- #
# Un jeu est le couple (rangs du joueur 1, rangs du joueur 2) sur les quatre
# issues (i, j), dans l'ordre (0,0), (0,1), (1,0), (1,1) ; rang 1 = meilleur.
# Chaque joueur classe donc les quatre issues : 4! par joueur, 576 tableaux.

RANGS = (1, 2, 3, 4)
PERMUTATIONS_RANGS = list(permutations(RANGS))
Jeu = tuple[tuple[int, ...], tuple[int, ...]]


def tous_les_jeux() -> Iterable[Jeu]:
    for p1 in PERMUTATIONS_RANGS:
        for p2 in PERMUTATIONS_RANGS:
            yield (p1, p2)


def equilibres_purs(jeu: Jeu) -> int:
    """Nombre d'équilibres purs du jeu (un point fixe du jeu best-response)."""
    p1, p2 = jeu
    total = 0
    for i in (0, 1):
        for j in (0, 1):
            issue = 2 * i + j
            if p1[issue] != min(p1[2 * i], p1[2 * i + 1]):
                continue
            if p2[issue] != min(p2[j], p2[2 + j]):
                continue
            total += 1
    return total


def renommer_actions(jeu: Jeu, permuter_lignes: bool, permuter_colonnes: bool) -> Jeu:
    """Renommage des actions : échange des lignes et/ou des colonnes."""
    p1, p2 = jeu
    q1 = [0] * 4
    q2 = [0] * 4
    for issue, (i, j) in enumerate(((0, 0), (0, 1), (1, 0), (1, 1))):
        ni = 1 - i if permuter_lignes else i
        nj = 1 - j if permuter_colonnes else j
        q1[2 * ni + nj] = p1[issue]
        q2[2 * ni + nj] = p2[issue]
    return (tuple(q1), tuple(q2))


def transposer(jeu: Jeu) -> Jeu:
    """Le joueur des colonnes passe devant : les rangs sont transposés."""
    p1, p2 = jeu
    t1 = [0] * 4
    t2 = [0] * 4
    for i in (0, 1):
        for j in (0, 1):
            t1[2 * i + j] = p1[2 * j + i]
            t2[2 * i + j] = p2[2 * j + i]
    return (tuple(t1), tuple(t2))


def echanger_joueurs(jeu: Jeu) -> Jeu:
    """Échange des joueurs : le joueur 2 prend la première place."""
    t1, t2 = transposer(jeu)
    return (t2, t1)


RENOMMAGE = (
    lambda jeu: jeu,
    lambda jeu: renommer_actions(jeu, True, False),
    lambda jeu: renommer_actions(jeu, False, True),
    lambda jeu: renommer_actions(jeu, True, True),
)
ECHANGE = (lambda jeu: jeu, echanger_joueurs)
GROUPE_8 = tuple(
    lambda jeu, a=a, b=b: b(a(jeu)) for a in RENOMMAGE for b in ECHANGE
)


def classes(elements: Sequence[Jeu], groupe: Sequence) -> dict[Jeu, int]:
    """Représentant minimal de chaque orbite, avec la taille de l'orbite."""
    orbites: dict[Jeu, int] = {}
    for element in elements:
        representant = min(groupe[i](element) for i in range(len(groupe)))
        orbites[representant] = orbites.get(representant, 0) + 1
    return orbites


def bloc_jeux_2x2() -> dict:
    """Les trois collections de la séance et leur répartition."""
    elements = list(tous_les_jeux())
    par_jeux = Counter(equilibres_purs(e) for e in elements)
    orbites_actions = classes(elements, RENOMMAGE)
    par_actions = Counter(equilibres_purs(k) for k in orbites_actions)
    orbites_joueurs = classes(elements, GROUPE_8)
    par_joueurs = Counter(equilibres_purs(k) for k in orbites_joueurs)
    return {
        "tableaux": {
            "total": len(elements),
            "equilibres_purs": {str(k): v for k, v in sorted(par_jeux.items())},
        },
        "apres_renommage_actions": {
            "total": len(orbites_actions),
            "equilibres_purs": {str(k): v for k, v in sorted(par_actions.items())},
        },
        "apres_echange_joueurs": {
            "total": len(orbites_joueurs),
            "equilibres_purs": {str(k): v for k, v in sorted(par_joueurs.items())},
        },
    }


# --------------------------------------------------------------------------- #
#  2. Les deux tableaux sans légende                                        #
# --------------------------------------------------------------------------- #
# Corpus fabriqué de la séance : 24 paires (thèse, objection), 8 lecteurs.
# Chaque lecteur rend un verdict « avant » et « après » la phrase d'objection.
# Le verdict d'un lecteur sur un texte est celui de la majorité de ses 24
# lectures ; une transition est « tombe -> tient », « tient -> tient » ou
# « tombe -> tombe ». Les deux expériences partagent le même corpus ; seule la
# phrase change.

PAIRES = 24
LECTEURS = 8
TRANSITIONS = ("tombe -> tient", "tient -> tient", "tombe -> tombe")
# Le lecteur qui ne bascule pas : il tient déjà la thèse (expérience 1) ou la
# perd encore (expérience 2). C'est toute la différence entre les deux tables.
LECTEUR_REBELLE = 7


def verdict_lecteur(avant: list[str], apres: list[str]) -> str:
    """Verdict majoritaire d'un lecteur sur les 24 paires."""
    compteurs = Counter(
        f"{a} -> {b}" for a, b in zip(avant, apres)
    )
    return compteurs.most_common(1)[0][0]


def corpus(experience: int, texte: str) -> dict[int, dict[str, list[str]]]:
    """Verdicts avant/après de chaque lecteur, pour une expérience et un texte.

    Expérience 1 : la phrase agit pareil sur les deux textes ; B tombait
    simplement un peu moins au départ, son lecteur le plus sceptique tenant
    déjà la thèse. Expérience 2 : la phrase agit moins sur B, ce même lecteur
    tombe et reste tombé.
    """
    avant: dict[int, list[str]] = {}
    apres: dict[int, list[str]] = {}
    for lecteur in range(LECTEURS):
        rebelle = texte == "B" and lecteur == LECTEUR_REBELLE
        if experience == 1:
            tient_avant = rebelle
            tient_apres = True
        else:
            tient_avant = False
            tient_apres = not rebelle
        avant[lecteur] = ["tient" if tient_avant else "tombe"] * PAIRES
        apres[lecteur] = ["tient" if tient_apres else "tombe"] * PAIRES
    return {"avant": avant, "apres": apres}


def case_tableau(experience: int, texte: str) -> dict[str, int]:
    """Répartition des 8 lecteurs entre les trois transitions."""
    donnees = corpus(experience, texte)
    repartition = Counter(
        verdict_lecteur(donnees["avant"][l], donnees["apres"][l])
        for l in range(LECTEURS)
    )
    return {t: repartition.get(t, 0) for t in TRANSITIONS}


def bascule_par_paire(experience: int, texte: str) -> list[int]:
    """Nombre de lecteurs qui basculent, pour chacune des 24 paires."""
    donnees = corpus(experience, texte)
    return [
        sum(
            1
            for l in range(LECTEURS)
            if donnees["avant"][l][p] == "tombe" and donnees["apres"][l][p] == "tient"
        )
        for p in range(PAIRES)
    ]


def bloc_tableaux() -> dict:
    """Les quatre cases des deux tableaux, et la domination de A sur B."""
    cases = {
        f"experience_{e}_texte_{t}": case_tableau(e, t)
        for e in (1, 2)
        for t in ("A", "B")
    }
    scores = {
        f"experience_{e}_texte_{t}": sum(bascule_par_paire(e, t))
        for e in (1, 2)
        for t in ("A", "B")
    }
    domination = {}
    for e in (1, 2):
        a = bascule_par_paire(e, "A")
        b = bascule_par_paire(e, "B")
        domination[f"experience_{e}"] = {
            "paires_ou_A_bat_B": sum(1 for x, y in zip(a, b) if x > y),
            "paires_totales": PAIRES,
        }
    return {
        "cases": cases,
        "bascules_cumulees": scores,
        "domination": domination,
    }


# --------------------------------------------------------------------------- #
#  3. Les trois joueurs de Wheeler                                            #
# --------------------------------------------------------------------------- #
# Joueur « sans mot » : à chaque question il écarte les mots incompatibles et
# répond au hasard parmi les mots restants. Joueur « mot en début de branche » :
# il tire un mot au début de la branche et s'y tient. Joueur « mot de session » :
# il garde le même mot d'une branche à l'autre.

Table = list[list[int]]


def loi_sans_mot(table: Table, mots: Sequence[int], questions: Sequence[int]) -> dict:
    """Loi des réponses du joueur sans mot (fractions exactes)."""
    if not questions:
        return {(): Fraction(1)}
    sortie: dict[tuple[int, ...], Fraction] = {}
    for reponse in (0, 1):
        compatibles = [m for m in mots if table[m][questions[0]] == reponse]
        if compatibles:
            for cle, poids in loi_sans_mot(
                table, compatibles, questions[1:]
            ).items():
                cle_complet = (reponse,) + cle
                sortie[cle_complet] = sortie.get(cle_complet, Fraction(0)) + poids * Fraction(
                    len(compatibles), len(list(mots))
                )
    return sortie


def loi_mot_fixe(table: Table, mots: Sequence[int], questions: Sequence[int]) -> dict:
    """Loi des réponses du joueur qui tire un mot et s'y tient."""
    sortie: dict[tuple[int, ...], Fraction] = {}
    for mot in mots:
        cle = tuple(table[mot][q] for q in questions)
        sortie[cle] = sortie.get(cle, Fraction(0)) + Fraction(1, len(list(mots)))
    return sortie


def mots_compatibles(table: Table, mots: Sequence[int], questions: Sequence[int], reponses: Sequence[int]) -> list[int]:
    """Mots compatibles avec une branche : mêmes réponses sur les questions posées."""
    return [
        m
        for m in mots
        if all(table[m][q] == r for q, r in zip(questions, reponses))
    ]


def egalite_exacte(table: Table, mots: Sequence[int], questions: Sequence[int]) -> bool:
    return loi_sans_mot(table, mots, questions) == loi_mot_fixe(table, mots, questions)


def loi_sans_mot_adaptative(
    table: Table,
    mots: Sequence[int],
    profondeur: int,
    choix_question,
    historique: tuple[tuple[int, int], ...] = (),
) -> dict:
    """Loi du joueur sans mot quand la question suivante dépend de l'historique."""
    if profondeur == 0:
        return {historique: Fraction(1)}
    sortie: dict[tuple[tuple[int, int], ...], Fraction] = {}
    question = choix_question(historique)
    for reponse in (0, 1):
        compatibles = [m for m in mots if table[m][question] == reponse]
        if compatibles:
            for cle, poids in loi_sans_mot_adaptative(
                table,
                compatibles,
                profondeur - 1,
                choix_question,
                historique + ((question, reponse),),
            ).items():
                sortie[cle] = sortie.get(cle, Fraction(0)) + poids * Fraction(
                    len(compatibles), len(list(mots))
                )
    return sortie


def loi_mot_fixe_adaptative(
    table: Table,
    mots: Sequence[int],
    profondeur: int,
    choix_question,
) -> dict:
    """Loi du joueur à mot fixe quand la question suivante dépend de l'historique."""
    sortie: dict[tuple[tuple[int, int], ...], Fraction] = {}
    for mot in mots:
        historique: tuple[tuple[int, int], ...] = ()
        for _ in range(profondeur):
            question = choix_question(historique)
            historique += ((question, table[mot][question]),)
        sortie[historique] = sortie.get(historique, Fraction(0)) + Fraction(
            1, len(list(mots))
        )
    return sortie


def bloc_wheeler(tirages: int = 20) -> dict:
    """Égalité des deux lois et cas des trois reprises incompatibles."""
    import random

    egalitees = 0
    echecs = 0
    for bits in product((0, 1), repeat=12):
        table = [list(bits[i : i + 4]) for i in (0, 4, 8)]
        if egalite_exacte(table, range(3), (0, 1)):
            egalitees += 1
        else:
            echecs += 1
    rng = random.Random(35183)
    for _ in range(tirages):
        table = [[rng.randint(0, 1) for _ in range(24)] for _ in range(64)]
        questions = rng.sample(range(24), 8)
        if egalite_exacte(table, range(64), questions):
            egalitees += 1
        else:
            echecs += 1
    # Questions choisies selon l'historique public.
    choix = lambda historique: (3 * len(historique) + sum(b for _, b in historique) * 5) % 24
    adaptatives = 0
    for _ in range(tirages):
        table = [[rng.randint(0, 1) for _ in range(24)] for _ in range(64)]
        if loi_sans_mot_adaptative(table, range(64), 6, choix) == loi_mot_fixe_adaptative(
            table, range(64), 6, choix
        ):
            adaptatives += 1
        else:
            echecs += 1

    # Cas bonus : trois reprises compatibles deux à deux, jamais les trois.
    table = [
        [0, 0, 1, 1, 0, 0],  # mot a
        [0, 0, 0, 1, 1, 0],  # mot b
        [1, 1, 0, 1, 0, 0],  # mot c
    ]
    mots = range(3)
    branches = (
        ((0, 1), (0, 0), {0, 1}),
        ((2, 3), (0, 1), {1, 2}),
        ((4, 5), (0, 0), {0, 2}),
    )
    compatibles = {
        f"reprise_{k + 1}": sorted(mots_compatibles(table, mots, q, r))
        for k, (q, r, _) in enumerate(branches)
    }
    paires = {}
    for a in range(3):
        for b in range(a + 1, 3):
            inter = set(compatibles[f"reprise_{a + 1}"]) & set(compatibles[f"reprise_{b + 1}"])
            paires[f"reprise_{a + 1}_reprise_{b + 1}"] = sorted(inter)
    tous = set(compatibles["reprise_1"]) & set(compatibles["reprise_2"]) & set(compatibles["reprise_3"])
    return {
        "egalites_exactes": egalitees,
        "egalites_adaptatives": adaptatives,
        "ecarts": echecs,
        "protocole": "toutes les tables de 3 mots et 4 questions, puis "
        f"{tirages} tables a la taille du protocole (64 mots, 24 questions, 8 par reprise), "
        f"puis {tirages} tables a questions adaptatives",
        "reprises_compatibles": compatibles,
        "intersections_par_paires": paires,
        "intersection_des_trois": sorted(tous),
    }


# --------------------------------------------------------------------------- #
#  4. Le banc de Čech d'ICT-15d                                               #
# --------------------------------------------------------------------------- #
# Les substrats et les trois proxys sont ceux du carnet publié : on rejoue ses
# cellules de génération, on ne réécrit pas la science du carnet.

FENETRES = (20, 25, 30, 35, 40)


def cellules_du_carnet(marqueur: str) -> str:
    carnet = json.loads(CARNET_CECH.read_text(encoding="utf-8"))
    for cellule in carnet["cells"]:
        if cellule["cell_type"] != "code":
            continue
        source = "".join(cellule["source"])
        if marqueur in source:
            return source
    raise SystemExit(f"cellule introuvable dans {CARNET_CECH} : {marqueur}")


def environnement_carnet() -> dict:
    """Rejoue les cellules d'import et de génération du carnet ICT-15d."""
    racine = CARNET_CECH.parent.parent
    cwd = Path.cwd()
    os.chdir(racine)
    try:
        espace: dict[str, object] = {"__name__": "__seance_carnet__"}
        exec(compile(cellules_du_carnet("# Imports et setup"), "<ict15d-imports>", "exec"), espace)
        exec(compile(cellules_du_carnet("# Re-générer les 4 substrats"), "<ict15d-substrats>", "exec"), espace)
    finally:
        os.chdir(cwd)
    return espace


def verdict_de_sections(CO, sections: dict[str, object]) -> str:
    rapport = CO.cech_obstruction_class(sections)
    return CO.cech_obstruction_verdict(rapport)


def bloc_cech(essais_bruit: int = 200, essais_melange: int = 500) -> dict:
    """Tableau ordre × fenêtre et témoins (bruit, mélange, grandeur remesurée)."""
    import numpy as np

    espace = environnement_carnet()
    CO = espace["CO"]
    proxys = espace["PROXIES"]
    substrats = espace["substrats_info"]

    ordres = list(permutations(proxys.keys()))
    par_substrat = {}
    for nom, (etats, n_symboles) in substrats.items():
        compte = {"NON_TRIVIAL": 0, "TRIVIAL": 0, "INCONCLUSIVE": 0}
        detail = {}
        somme_ratios = 0.0
        for ordre in ordres:
            proxies_ordonnes = {nom_proxy: proxys[nom_proxy] for nom_proxy in ordre}
            for fenetre in FENETRES:
                sections = CO.proxy_sections(etats, n_symboles, fenetre, proxies_ordonnes)
                if len(set(len(v) for v in sections.values())) != 1:
                    continue
                rapport = CO.cech_obstruction_class(sections)
                verdict = CO.cech_obstruction_verdict(rapport)
                somme_ratios += float(rapport["obstruction_ratio"])
                compte[verdict] = compte.get(verdict, 0) + 1
                detail[f"{'+'.join(ordre)}_f{fenetre}"] = verdict
        par_substrat[nom] = {
            "non_trivial": compte.get("NON_TRIVIAL", 0),
            "essais": sum(compte.values()),
            "verdicts": detail,
            "score_moyen": somme_ratios / max(1, sum(compte.values())),
        }

    # Témoin 1 : trois colonnes de bruit indépendant.
    rng = np.random.default_rng(35130)
    bruit_non_trivial = 0
    somme_bruit = 0.0
    for _ in range(essais_bruit):
        colonnes = {
            f"bruit_{k}": rng.normal(size=30) for k in range(3)
        }
        rapport = CO.cech_obstruction_class(colonnes)
        somme_bruit += float(rapport["obstruction_ratio"])
        if CO.cech_obstruction_verdict(rapport) == "NON_TRIVIAL":
            bruit_non_trivial += 1

    # Témoin 2 : les vraies colonnes, fenêtres mélangées séparément.
    melange = {}
    for nom, (etats, n_symboles) in substrats.items():
        sections = CO.proxy_sections(etats, n_symboles, 30, proxys)
        compte = 0
        somme_scores = 0.0
        for _ in range(essais_melange):
            melanges = {cle: rng.permutation(valeurs) for cle, valeurs in sections.items()}
            rapport = CO.cech_obstruction_class(melanges)
            somme_scores += float(rapport["obstruction_ratio"])
            if CO.cech_obstruction_verdict(rapport) == "NON_TRIVIAL":
                compte += 1
        melange[nom] = {
            "non_trivial": compte,
            "essais": essais_melange,
            "score_moyen_reel": par_substrat[nom]["score_moyen"],
            "score_moyen_melange": somme_scores / essais_melange,
        }

    # Témoin 3 : une seule grandeur mesurée trois fois, bruit croissant.
    etats, n_symbols = substrats["gray_scott"]
    sections = CO.proxy_sections(etats, n_symbols, 30, proxys)
    base = sections["spectral_gap"]
    ecarts = base.std()
    remeasure = {}
    for sigma in (0.0, 0.1, 0.2, 0.3, 0.5):
        compte = 0
        for _ in range(essais_bruit):
            colonnes = {
                f"mesure_{k}": base + rng.normal(scale=sigma * ecarts, size=base.size)
                for k in range(3)
            }
            if verdict_de_sections(CO, colonnes) == "NON_TRIVIAL":
                compte += 1
        remeasure[f"sigma_{sigma}"] = {
            "non_trivial": compte,
            "essais": essais_bruit,
        }
    return {
        "fenetres": list(FENETRES),
        "ordres": ["+".join(o) for o in ordres],
        "par_substrat": par_substrat,
        "bruit_independant": {
            "non_trivial": bruit_non_trivial,
            "essais": essais_bruit,
            "score_moyen": somme_bruit / essais_bruit,
        },
        "fenetres_melangees": melange,
        "une_grandeur_remeasuree": remeasure,
    }


# --------------------------------------------------------------------------- #
#  Rendu                                                                      #
# --------------------------------------------------------------------------- #


def rendre_jeux(bloc: dict) -> str:
    lignes = []
    for cle, titre in (
        ("tableaux", "tableaux"),
        ("apres_renommage_actions", "après renommage des actions"),
        ("apres_echange_joueurs", "en échangeant aussi les joueurs"),
    ):
        entree = bloc[cle]
        repartition = entree["equilibres_purs"]
        detail = " | ".join(
            f"{repartition.get(str(k), 0)}" for k in (0, 1, 2)
        )
        lignes.append(f"| {titre} | {entree['total']} | {detail} |")
    return "\n".join(lignes)


def rendre_tableaux(bloc: dict) -> str:
    lignes = []
    for experience in (1, 2):
        for texte in ("A", "B"):
            case = bloc["cases"][f"experience_{experience}_texte_{texte}"]
            lignes.append(
                f"| expérience {experience}, texte {texte} | "
                f"{case['tombe -> tient']} | {case['tient -> tient']} | {case['tombe -> tombe']} |"
            )
    return "\n".join(lignes)


def main() -> None:
    analyseur = argparse.ArgumentParser(
        description="Recalcule les chiffres de la séance « Un bon score, deux histoires »."
    )
    analyseur.add_argument(
        "--section",
        choices=("tout", "2x2", "tableaux", "wheeler", "cech"),
        default="tout",
        help="bloc de chiffres à recalculer (défaut : tout)",
    )
    analyseur.add_argument("--essais-bruit", type=int, default=200)
    analyseur.add_argument("--essais-melange", type=int, default=500)
    analyseur.add_argument("--json", action="store_true", help="sortie JSON")
    arguments = analyseur.parse_args()

    resultat: dict[str, object] = {}
    if arguments.section in ("tout", "2x2"):
        resultat["jeux_2x2"] = bloc_jeux_2x2()
    if arguments.section in ("tout", "tableaux"):
        resultat["tableaux_sans_legende"] = bloc_tableaux()
    if arguments.section in ("tout", "wheeler"):
        resultat["joueurs_wheeler"] = bloc_wheeler()
    if arguments.section in ("tout", "cech"):
        resultat["banc_cech"] = bloc_cech(arguments.essais_bruit, arguments.essais_melange)

    if arguments.json:
        print(json.dumps(resultat, ensure_ascii=False, indent=2))
        return

    if "jeux_2x2" in resultat:
        print("== Jeux 2x2 (equilibres purs : 0 | 1 | 2) ==")
        print("| Ce qu'on compte | Total | 0 | 1 | 2 |")
        print("|---|---:|---:|---:|---:|")
        print(rendre_jeux(resultat["jeux_2x2"]))
        print()
    if "tableaux_sans_legende" in resultat:
        print("== Les deux tableaux sans legende (8 lecteurs) ==")
        print("| Case | tombe -> tient | tient -> tient | tombe -> tombe |")
        print("|---|---:|---:|---:|")
        print(rendre_tableaux(resultat["tableaux_sans_legende"]))
        print()
        for cle, valeur in resultat["tableaux_sans_legende"]["domination"].items():
            print(f"{cle} : A bat B sur {valeur['paires_ou_A_bat_B']} paires sur {valeur['paires_totales']}")
        print()
    if "joueurs_wheeler" in resultat:
        wheeler = resultat["joueurs_wheeler"]
        print("== Les trois joueurs de Wheeler ==")
        print(f"egalites exactes : {wheeler['egalites_exactes']} ({wheeler['protocole']})")
        print(f"reprises compatibles : {wheeler['reprises_compatibles']}")
        print(f"intersections par paires : {wheeler['intersections_par_paires']}")
        print(f"intersection des trois : {wheeler['intersection_des_trois']}")
        print()
    if "banc_cech" in resultat:
        cech = resultat["banc_cech"]
        print("== Banc de Cech d'ICT-15d ==")
        for nom, entree in cech["par_substrat"].items():
            print(f"{nom:>12s} : NON_TRIVIAL {entree['non_trivial']}/{entree['essais']}")
        bruit = cech["bruit_independant"]
        print(
            f"bruit independant : {bruit['non_trivial']}/{bruit['essais']} "
            f"(score moyen {bruit['score_moyen']:.3f})"
        )
        for nom, entree in cech["fenetres_melangees"].items():
            print(
                f"fenetres melangees {nom:>12s} : {entree['non_trivial']}/{entree['essais']} "
                f"(score moyen {entree['score_moyen_reel']:.3f} contre "
                f"{entree['score_moyen_melange']:.3f})"
            )
        for cle, entree in cech["une_grandeur_remeasuree"].items():
            print(f"une grandeur remesuree {cle} : {entree['non_trivial']}/{entree['essais']}")


if __name__ == "__main__":
    main()
