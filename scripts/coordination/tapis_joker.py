#!/usr/bin/env python3
"""Le JOKER : un glob qui ne designe qu'UN SEUL fichier suivi vaut ce fichier.

Arbitrage du coordinateur (30/12/2026, DM `c0471-ai01-coursia2`, point 1) sur
#35016 : « Un joker qui ne designe qu'un seul fichier suivi vaut ce fichier.
Au-dela d'un fichier, on garde le comportement actuel, qui bloque par
prudence. »

Le symptome (#35016) : le claim porte `paths:
MyIA.AI.Notebooks/SciencesCalcul/Physique/PhysiqueML/PhysiqueML-02-*.ipynb`
-- un joker qui ne designe qu'UN fichier suivi -- et la livraison porte le
chemin exact de ce fichier. La doctrine « un glob ne certifie jamais la
completude » laissait alors l'issue livree dans la rotation, pour toujours.

Ce module **mesure** ce qu'un joker designe ; il ne decide rien. La decision
reste dans `coordination.tapis_perimetre`, qui applique la regle.

La mesure est **injectee** (`suivis`) : la liste des fichiers suivis vient de
`check_lane_claim`, l'organe qui fait autorite sur les claims, et le matcher
est le sien. Sans mesure (`None`), aucun joker n'est resolu : il reste un
glob (fail-CLOSED).
"""
from __future__ import annotations

import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import check_lane_claim

#: Les caracteres qui font d'un perimetre un **glob** plutot qu'un chemin.
GLOBS = ("*", "?", "[")


def est_glob(entree: str) -> bool:
    """Vrai si l'entree de perimetre est un glob (elle ne dit pas combien
    de fichiers elle attend)."""
    return any(c in entree for c in GLOBS)


def suivis(repo_root: str | None = None) -> list[str] | None:
    """La liste des fichiers suivis du depot -- la mesure que `check_lane_claim`
    tient et memoise ; `None` si la lecture echoue (aucune mesure, donc aucun
    joker resolu).

    La racine par defaut est la racine du depot, **pas** le repertoire
    courant : `git ls-files` ne liste que le sous-arbre courant.
    """
    if repo_root is None:
        repo_root = str(Path(__file__).resolve().parents[2])
    return check_lane_claim._git_tracked_files(repo_root)


def mesure(entrees: list[str], injectee: list[str] | None = None) -> list[str] | None:
    """La liste des fichiers suivis -- lue sur place **seulement** si l'un des
    perimetres porte un joker.

    Le tapis lit des centaines d'issues par passe ; mesurer la liste pour une
    issue dont le perimetre n'a aucun joker coute un `git ls-files` pour rien
    (et casse les tests dont la sentinelle interdit tout processus).
    `injectee` : une mesure deja fournie par l'appelant (les tests la
    fournissent) -- elle est rendue telle quelle, sans lecture.
    """
    if injectee is not None:
        return injectee
    if any(est_glob(e) for e in entrees):
        return suivis()
    return None


def designe(entree: str, suivis: list[str] | None) -> list[str]:
    """Les fichiers suivis que l'entree designe -- le matcher de
    `check_lane_claim`, pas un autre."""
    if not est_glob(entree) or not suivis:
        return []
    indices = check_lane_claim._matching_tracked_indices([entree], suivis)
    return [suivis[i] for i in sorted(indices)]


def resoudre(entree: str, suivis: list[str] | None) -> str | None:
    """Le fichier unique designe par le joker ; `None` quand l'entree n'est
    pas un joker a un seul fichier suivi (joker large, joker sans fichier
    suivi, ou entree explicite).

    C'est la regle elle-meme : au-dela d'un fichier, rien n'est resolu et le
    joker reste un glob.
    """
    if not est_glob(entree) or not suivis:
        return None
    fichiers = designe(entree, suivis)
    return fichiers[0] if len(fichiers) == 1 else None
