"""Étalonnage de la distance de Ruzsa sur la strate zéro (Epic #32077, pli 3.3).

Objet. Le tore 3×3 a 512 configurations, qui forment le groupe F_2^9 (XOR case
par case), et la règle de Life (B3/S23) y donne une dynamique déterministe. On y
mesure ce que ``d_ruzsa`` distingue, confond et ne voit pas quand on l'applique
à des partitions des configurations.

Deux partitions :

* ``P`` regroupe les configurations qui ont le même successeur (partition « par
  destin » d'ICT-01) ;
* ``Q`` est ``P`` dont on complémente chaque configuration, classe par classe.

Complémenter est une translation de F_2^9 : ``P`` et ``Q`` ont donc les mêmes
lois de différence, et toutes les distances de Ruzsa entre classes coïncident.
L'effectivité de la chaîne induite par Life, elle, ne coïncide pas.

Contrôles : la dynamique conjuguée par le complément ; les 512 translations ;
un automate linéaire (XOR des quatre voisins) sur le même tore ; la loi de
Z/512, qui n'est pas celle du tore.

Les effectivités viennent de ``ict.causal_emergence.partition_profile``, la
règle de Life de ``ict.life.next_generation``, la distance de l'organe
``SciencesCalcul/Mathematiques/Analyse/ruzsa.py``. Ce couple a d'abord été calculé hors du
dépôt le 19/12/2026 (commentaire de #32077) ; ce module le rejoue avec les
fonctions de la série.

Résultat (``results/etalon_tore_ruzsa.json``)

* confondu : les 16 384 distances entre classes sont égales pour ``P`` et ``Q``,
  alors que l'effectivité vaut 447/448 pour ``P`` et 0 pour ``Q`` ; sur les 512
  translations de ``P`` elle parcourt [0 ; 0,998] selon le seul poids de la
  translation ;
* observable qui sépare : où vont deux classes à un élément. Aucune des 7 875
  paires ne se confond sous ``P``, toutes se confondent sous ``Q`` ;
* non vu, partition par population : les poids ``w`` et ``9 - w`` ont les mêmes
  distances à toutes les classes, alors qu'à poids 3 la grille se remplit, à
  poids 6 elle meurt, à poids 4 elle reste et à poids 5 elle meurt ;
* distingué : la distance d'une classe à elle-même (0,758 bit pour la classe de
  302 états, 1,503 pour celle de 84) ;
* automate linéaire : ``Q`` redonne la partition ``P``, la confusion n'a plus
  d'effet ;
* loi de groupe : sous Z/512 les distances changent, mais le complément valant
  ``511 - x``, ``P`` et ``Q`` y restent indistinguables.

Limites. ``P`` est construite à partir du successeur connu : c'est un étalon de
sensibilité de l'instrument, pas une découverte d'échelle. Life est très
dégénérée sur ce tore (3 cellules vivantes remplissent la grille, 4 sont un
point fixe, tout autre état meurt) : les 126 classes à un élément sont des
points fixes. Rien n'est établi pour un tore plus grand. L'égalité des distances
sous translation est une identité, ``(x^u) ^ (y^u) = x^y`` ; elle est vérifiée
numériquement sur ``Q``.

Usage, depuis ``ICT-Series/`` ::

    python -m ict.etalon_tore_ruzsa ict/results/etalon_tore_ruzsa.json
"""

from __future__ import annotations

import importlib.util
import json
import sys
from pathlib import Path
from typing import Callable, Dict, List, Sequence

import numpy as np

from ict.causal_emergence import effectiveness, partition_profile
from ict.life import next_generation

_RUZSA = (
    Path(__file__).resolve().parents[3] / "SciencesCalcul" / "Mathematiques" / "Analyse" / "ruzsa.py"
)


def _charger_ruzsa():
    """Charge l'organe de la série Analyse sans toucher à ``sys.path``."""
    spec = importlib.util.spec_from_file_location("analyse_ruzsa", _RUZSA)
    if spec is None or spec.loader is None:
        raise ImportError(f"organe Ruzsa introuvable : {_RUZSA}")
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


ruzsa = _charger_ruzsa()

N_CASES = 9
N_ETATS = 2**N_CASES
COMPLEMENT = N_ETATS - 1

Partition = List[List[int]]


# ------------------------------------------------------------------ dynamiques
def grille(x: int) -> np.ndarray:
    """Configuration 3×3 codée par ``x`` (bit ``3*ligne + colonne``)."""
    return np.array([(x >> i) & 1 for i in range(N_CASES)], dtype=np.uint8).reshape(3, 3)


def entier(g: np.ndarray) -> int:
    """Réciproque de :func:`grille`."""
    return int(sum(int(bit) << i for i, bit in enumerate(np.asarray(g).ravel())))


def successeur_life() -> List[int]:
    """Table des successeurs de Life sur le tore 3×3."""
    return [entier(next_generation(grille(x))) for x in range(N_ETATS)]


def successeur_xor() -> List[int]:
    """Automate linéaire témoin : chaque case devient le XOR de ses 4 voisines."""
    table = []
    for x in range(N_ETATS):
        g = grille(x)
        voisins = [np.roll(g, pas, axis=axe) for axe in (0, 1) for pas in (-1, 1)]
        table.append(entier(np.bitwise_xor.reduce(voisins)))
    return table


# ------------------------------------------------------------------ partitions
def fibres(cle: Sequence[int]) -> Partition:
    """Regroupe les états qui ont la même valeur de ``cle``."""
    groupes: Dict[int, List[int]] = {}
    for x, valeur in enumerate(cle):
        groupes.setdefault(valeur, []).append(x)
    return list(groupes.values())


def translater(partition: Partition, u: int) -> Partition:
    """Translate chaque état de chaque classe par ``u`` dans F_2^9."""
    return [[x ^ u for x in classe] for classe in partition]


def meme_partition(a: Partition, b: Partition) -> bool:
    return {frozenset(c) for c in a} == {frozenset(c) for c in b}


# ------------------------------------------------------------------ mesures
def tpm(successeur: Sequence[int]) -> np.ndarray:
    """Matrice de transition 512×512 d'une dynamique déterministe."""
    matrice = np.zeros((N_ETATS, N_ETATS))
    matrice[np.arange(N_ETATS), np.asarray(successeur)] = 1.0
    return matrice


def effectivite(partition: Partition, matrice: np.ndarray) -> float:
    """Effectivité de la chaîne induite sur les classes (arrondie à 12 décimales)."""
    return round(float(partition_profile(matrice, partition)["effectiveness"]), 12) + 0.0


def matrice_ruzsa(partition: Partition, difference: Callable) -> np.ndarray:
    """Distances de Ruzsa entre les lois uniformes sur les classes."""
    lois = [ruzsa.loi_uniforme(classe) for classe in partition]
    n = len(lois)
    distances = np.zeros((n, n))
    for i in range(n):
        for j in range(i, n):
            distances[i, j] = distances[j, i] = ruzsa.d_ruzsa(lois[i], lois[j], difference)
    return distances


def paires_de_singletons_confondues(partition: Partition, successeur: Sequence[int]) -> dict:
    """Observable séparant ``P`` de ``Q`` : où vont deux classes à un élément ?

    Pour chaque paire de classes singletons distinctes, leurs successeurs
    tombent-ils dans la même classe de la partition ?
    """
    classe_de = {x: i for i, classe in enumerate(partition) for x in classe}
    arrivees = [classe_de[successeur[classe[0]]] for classe in partition if len(classe) == 1]
    n = len(arrivees)
    confondues = sum(
        1 for i in range(n) for j in range(i + 1, n) if arrivees[i] == arrivees[j]
    )
    return {"singletons": n, "paires": n * (n - 1) // 2, "paires_confondues": confondues}


def partition_par_population(successeur: Sequence[int]) -> dict:
    """La partition « par population » d'ICT-01, lue par ``d_ruzsa``.

    La classe de poids ``9 - w`` est celle de poids ``w`` translatée par 511 :
    la distance ne peut pas les séparer. On le mesure, avec les successeurs.
    """
    classes = [[x for x in range(N_ETATS) if bin(x).count("1") == w] for w in range(N_CASES + 1)]
    distances = matrice_ruzsa(classes, ruzsa.difference_xor)
    return {
        "classes": len(classes),
        "ecart_maximal_entre_w_et_9_moins_w": round(
            float(np.max(np.abs(distances - distances[::-1, :]))), 9
        ),
        "poids_des_successeurs": {
            str(w): sorted({bin(successeur[x]).count("1") for x in classe})
            for w, classe in enumerate(classes)
        },
    }


def _tailles(partition: Partition) -> dict:
    tailles = sorted((len(c) for c in partition), reverse=True)
    return {str(t): tailles.count(t) for t in sorted(set(tailles), reverse=True)}


def mesurer() -> dict:
    """Toutes les mesures de l'étalonnage, sous une forme sérialisable."""
    life = successeur_life()
    matrice = tpm(life)
    p = fibres(life)
    q = translater(p, COMPLEMENT)

    d_p = matrice_ruzsa(p, ruzsa.difference_xor)
    d_q = matrice_ruzsa(q, ruzsa.difference_xor)

    # Dynamique conjuguée par le complément : un vrai changement de coordonnées.
    conjuguee = [life[x ^ COMPLEMENT] ^ COMPLEMENT for x in range(N_ETATS)]

    # Les 512 translations de P : mêmes distances, effectivités variables.
    par_poids: Dict[int, List[float]] = {}
    for u in range(N_ETATS):
        par_poids.setdefault(bin(u).count("1"), []).append(effectivite(translater(p, u), matrice))

    lineaire = successeur_xor()
    matrice_lin = tpm(lineaire)
    p_lin = fibres(lineaire)
    q_lin = translater(p_lin, COMPLEMENT)

    cyclique = ruzsa.difference_mod(N_ETATS)
    grandes = [c for c in p if len(c) > 1]

    def distance_a_soi(classe: List[int], difference: Callable) -> float:
        loi = ruzsa.loi_uniforme(classe)
        return round(ruzsa.d_ruzsa(loi, loi, difference), 9) + 0.0

    return {
        "reference_ict01": {
            "micro": round(float(effectiveness(matrice)), 9),
            "population": round(effectivite(fibres([bin(x).count("1") for x in range(N_ETATS)]), matrice), 9),
        },
        "partition_p": {"classes": len(p), "tailles": _tailles(p)},
        "distances_p_et_q": {
            "paires_de_classes": d_p.size,
            "ecart_maximal": float(np.max(np.abs(d_p - d_q))),
        },
        "effectivite": {
            "p": effectivite(p, matrice),
            "q": effectivite(q, matrice),
            "q_dynamique_conjuguee": effectivite(q, tpm(conjuguee)),
        },
        "singletons": {
            "p": paires_de_singletons_confondues(p, life),
            "q": paires_de_singletons_confondues(q, life),
        },
        "partition_par_population": partition_par_population(life),
        "translations_de_p_par_poids": {
            str(k): {"translations": len(v), "effectivite_min": min(v), "effectivite_max": max(v)}
            for k, v in sorted(par_poids.items())
        },
        "automate_xor": {
            "classes": len(p_lin),
            "tailles": _tailles(p_lin),
            "q_egale_p": meme_partition(p_lin, q_lin),
            "effectivite_p": effectivite(p_lin, matrice_lin),
            "effectivite_q": effectivite(q_lin, matrice_lin),
            "distance_maximale_entre_classes": round(
                float(np.max(np.abs(matrice_ruzsa(p_lin, ruzsa.difference_xor)))), 9
            ),
        },
        "temoins_de_la_distance": {
            "a_soi_0123": distance_a_soi([0, 1, 2, 3], ruzsa.difference_xor),
            "a_soi_0124": distance_a_soi([0, 1, 2, 4], ruzsa.difference_xor),
        },
        "groupe": {
            "classes_non_ponctuelles": [
                {
                    "taille": len(c),
                    "a_soi_xor": distance_a_soi(c, ruzsa.difference_xor),
                    "a_soi_z512": distance_a_soi(c, cyclique),
                }
                for c in sorted(grandes, key=len, reverse=True)
            ],
            "ecart_maximal_p_q_sous_z512": round(
                float(np.max(np.abs(matrice_ruzsa(p, cyclique) - matrice_ruzsa(q, cyclique)))), 9
            ),
        },
    }


def main(argv: Sequence[str]) -> int:
    rapport = json.dumps(mesurer(), ensure_ascii=False, indent=2) + "\n"
    if argv:
        Path(argv[0]).write_text(rapport, encoding="utf-8", newline="\n")
    print(rapport, end="")
    return 0


if __name__ == "__main__":
    raise SystemExit(main(sys.argv[1:]))
