"""Metriques du controle de relecture et du temoin de transfert (#35181).

Numpy uniquement (regle d'architecture de la serie : ``ict/`` n'importe pas
torch ; le GPU est confine aux scripts de ``scripts/``).

Deux besoins distincts, deux familles de fonctions.

**Le controle de relecture.** Un agent joue a pleine vitesse ; son texte
complet est ensuite relu mot par mot par les memes poids, dans un moteur qui
expose les etats internes. Avant de croire une mesure prise par ce moteur de
relecture, il faut savoir si **le moteur de relecture aurait bien choisi les
memes mots** que le serveur (:func:`divergence_positions`). Sans cela, on
sonde un autre agent que celui qui a joue.

**Le temoin de transfert.** Un SAE appris sur un modele de base est-il
applicable a son jumeau conversationnel ? La question se pose sur un profil
d'activation par feature (:func:`signed_contrast`), et se lit sur un rang
(:func:`permutation_null_spearman`) : le profil du jumeau doit rester
aligne sur celui de la base, et le temoin -- les memes valeurs **redistribuees
au hasard** sur les memes features, donc meme richesse et aucun sens -- donne
la limite sous laquelle l'alignement ne prouve rien.

Le seuil de decision du transfert est donc **auto-calibre** : il n'est pas
ecrit a l'avance en dur, il est donne par le maximum de la distribution
nulle (:func:`permutation_null_spearman`). C'est la seule maniere d'ecrire un
seuil qui ne depend pas du resultat qu'il doit arbitrer.
"""

from __future__ import annotations

import numpy as np

from .assembly_index import spearman

__all__ = [
    "divergence_positions",
    "signed_contrast",
    "permutation_null_spearman",
]


def divergence_positions(reference, replay) -> dict:
    """Compare deux suites de jetons position par position.

    ``reference`` est la suite **emise** (les jetons que le serveur a
    reellement produits), ``replay`` la suite **rejouee** (ce que le moteur
    de relecture aurait choisi a la meme position). La divergence se compte
    sur les positions communes ; un ecart de longueur est **rapporte**, pas
    masque : deux suites de longueurs differentes n'ont pas le meme nombre de
    positions comparables, et confondre les deux reviendrait a comparer des
    taux calcules sur des bases differentes.

    Parameters
    ----------
    reference, replay : array-like
        Sequences d'identifiants de jetons.

    Returns
    -------
    dict
        ``n_positions`` (positions comparees), ``n_divergent``,
        ``share`` (part des positions divergentes, dans [0, 1]),
        ``first_divergent_index`` (-1 si aucune divergence),
        ``n_length_mismatch`` (longueur de la suite la plus longue moins la
        plus courte), ``n_reference``, ``n_replay``.
    """
    ref = np.asarray(reference, dtype=np.int64).ravel()
    rep = np.asarray(replay, dtype=np.int64).ravel()
    n_common = int(min(ref.size, rep.size))
    if n_common == 0:
        return {"n_positions": 0, "n_divergent": 0, "share": 0.0,
                "first_divergent_index": -1,
                "n_length_mismatch": int(abs(ref.size - rep.size)),
                "n_reference": int(ref.size), "n_replay": int(rep.size)}
    diff = ref[:n_common] != rep[:n_common]
    n_divergent = int(diff.sum())
    where = np.flatnonzero(diff)
    return {
        "n_positions": n_common,
        "n_divergent": n_divergent,
        "share": float(n_divergent) / float(n_common),
        "first_divergent_index": int(where[0]) if where.size else -1,
        "n_length_mismatch": int(abs(ref.size - rep.size)),
        "n_reference": int(ref.size),
        "n_replay": int(rep.size),
    }


def signed_contrast(mean_a, mean_b) -> np.ndarray:
    """Contraste signe entre deux vecteurs d'activation moyenne.

    ``mean_a - mean_b`` : positif, la feature s'active davantage dans le jeu
    ``a`` que dans le jeu ``b``. Le signe est ce qui rend la comparaison
    entre deux modeles possible -- une variance inter-jeux, elle, n'a pas de
    signe et ne dit pas *quel* regime la feature distingue.
    """
    a = np.asarray(mean_a, dtype=np.float64).ravel()
    b = np.asarray(mean_b, dtype=np.float64).ravel()
    if a.shape != b.shape:
        raise ValueError(
            f"contraste impossible : vecteurs de tailles differentes "
            f"({a.size} et {b.size}).")
    return a - b


def permutation_null_spearman(base_profile, twin_profile, n_perm: int = 1000,
                              seed: int = 0) -> dict:
    """Test de permutation sur le rang de deux profils de features.

    Le profil observe est le rang de Spearman entre le profil de la base et
    celui du jumeau, sur le panel de features. Le **temoin** redistribue les
    valeurs du jumeau au hasard sur les memes features : meme richesse, aucun
    sens. C'est ce temoin qui donne le seuil -- le maximum de la distribution
    nulle -- et non une constante ecrite a l'avance, qui dependrait du
    resultat qu'elle doit arbitrer.

    La permutation est une redistribution *des valeurs du jumeau* (indice de
    permutation), pas un classement re-tire : les deux vecteurs gardent leur
    distribution, seule l'association feature par feature est detruite.

    Parameters
    ----------
    base_profile, twin_profile : array-like
        Valeurs par feature, de meme longueur.
    n_perm : int
        Nombre de permutations (1000 par defaut).
    seed : int
        Graine du melange, pour que la distribution nulle soit reproductible.

    Returns
    -------
    dict
        ``observed`` (rho observe), ``null_max``, ``null_mean``,
        ``null_p95``, ``n_perm``, ``p_value`` (fraction des permutations au
        moins egales a l'observe, plus un, forme conservative),
        ``exceeds_null_max`` (booleen), ``n_panel``.
    """
    base = np.asarray(base_profile, dtype=np.float64).ravel()
    twin = np.asarray(twin_profile, dtype=np.float64).ravel()
    if base.shape != twin.shape:
        raise ValueError(
            f"profils de tailles differentes : {base.size} et {twin.size}.")
    if base.size < 2:
        raise ValueError(
            f"panel de {base.size} feature(s) : un rang n'y est pas defin "
            "(il faut au moins deux features).")
    observed = float(spearman(base, twin))
    rng = np.random.default_rng(seed)
    null = np.empty(int(n_perm), dtype=np.float64)
    for i in range(null.size):
        null[i] = spearman(base, rng.permutation(twin))
    n_ge = int(np.count_nonzero(null >= observed))
    return {
        "observed": observed,
        "null_max": float(null.max()),
        "null_mean": float(null.mean()),
        "null_p95": float(np.quantile(null, 0.95)),
        "n_perm": int(null.size),
        "p_value": float(n_ge + 1) / float(null.size + 1),
        "exceeds_null_max": bool(observed > float(null.max())),
        "n_panel": int(base.size),
    }
