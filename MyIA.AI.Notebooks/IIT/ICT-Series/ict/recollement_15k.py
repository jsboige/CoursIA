"""Moteur Life / 15k -- transcription fidele des cellules 4, 7 et 10 du carnet
`ICT-15-IntegratedComplexity/ICT-15k-RecollementMacroCells-Python.ipynb`.

Le carnet est la source de verite : les fonctions `voisins`, `pas_suivant`,
`periode`, `pas_diagonal`, `centre_m`, `pas_patch_centre`, `valeur_locale`,
`valeur_isolee`, `corpus_frontiere`, `predire_recolle` et `experience` sont
recopiees telles quelles (corps identique). Le test
`ict/tests/test_recollement_15k.py` verifie la transcription contre les sorties
committees du carnet (calibration B3/S23, corpus frontiere et soupe graine 7,
marges 0 et 1) : une derive du carnet fait rougir le test, pas passer la mesure.

Les fonctions suffixees `_amend` / `_trace`, `open_of_index`, `experience_amend`
et `experience_amend_keys` sont des constructions de mesure ajoutees pour le
protocole de l'etape D (`ict/measure_15k_native.py`) ; elles s'appuient
exclusivement sur les fonctions transcrites et ne touchent pas au carnet.

Reference : `docs/ict/strates-as-adjunctions-prototype.md` § 4.5 (bras
Solidite), ou la mesure de ce moteur est citee comme limite du bras.
"""

from __future__ import annotations

from typing import Dict, Optional, Set, Tuple

import numpy as np

M = 4  # taille de macrocell (k = 2)


# --------------------------------------------------------------------------- #
#  CELL 4 — moteur B3/S23 naif : la verite terrain                            #
# --------------------------------------------------------------------------- #
def voisins(g):
    """Nombre de voisins vivants (voisinage de Moore, rayon 1), bord mort."""
    gi = g.astype(np.int32)
    n = np.zeros(g.shape, dtype=np.int32)
    n[1:-1, 1:-1] = (gi[:-2, :-2] + gi[:-2, 1:-1] + gi[:-2, 2:]
                     + gi[1:-1, :-2] + gi[1:-1, 2:]
                     + gi[2:, :-2] + gi[2:, 1:-1] + gi[2:, 2:])
    return n


def pas_suivant(g):
    gp = np.pad(g.astype(bool), 1)
    n = voisins(gp)
    out = (n[1:-1, 1:-1] == 3) | (gp[1:-1, 1:-1] & (n[1:-1, 1:-1] == 2))
    return out


def periode(pattern, tmax=12, T=40):
    """Periode d'un motif centre dans une grille vide."""
    g0 = np.zeros((T, T), dtype=bool)
    ph, pw = pattern.shape
    o = (T - max(ph, pw)) // 2
    g0[o:o+ph, o:o+pw] = pattern
    g = g0.copy()
    for t in range(1, tmax + 1):
        g = pas_suivant(g)
        if np.array_equal(g, g0):
            return t
    return None


def pas_diagonal(pattern, T=40, tmax=8):
    """Pas necessaires a un vaisseau pour se translater d'une case diagonale."""
    g = np.zeros((T, T), dtype=bool)
    ph, pw = pattern.shape
    o = (T - max(ph, pw)) // 2
    g[o:o+ph, o:o+pw] = pattern
    for t in range(1, tmax + 1):
        g = pas_suivant(g)
        if np.array_equal(g[o+1:o+1+ph, o+1:o+1+pw], pattern):
            return t
    return None


blinker = np.array([[1, 1, 1]])
glider = np.array([[0, 1, 0], [0, 0, 1], [1, 1, 1]])


# --------------------------------------------------------------------------- #
#  CELL 7 — patch, cle canonique, memo                                         #
# --------------------------------------------------------------------------- #
def centre_m(res, m):
    """Carre central m x m d'un resultat plus grand."""
    q = res.shape[0]
    c0 = (q - m) // 2
    return res[c0:c0+m, c0:c0+m]


def pas_patch_centre(patch):
    """Pas suivant des seules cellules du patch a voisinage complet."""
    n = voisins(patch.astype(bool))
    out = np.zeros(patch.shape, dtype=bool)
    out[1:-1, 1:-1] = (n[1:-1, 1:-1] == 3) | (patch[1:-1, 1:-1] & (n[1:-1, 1:-1] == 2))
    return out[1:-1, 1:-1]


def valeur_locale(patch, m):
    """Valeur d'une macrocell dont on connait le patch REEL (marge comprise)."""
    return centre_m(pas_patch_centre(patch), m)


def valeur_isolee(inter, m):
    """Valeur calculee comme si la macrocell etait seule au monde (bord mort)."""
    return centre_m(pas_patch_centre(np.pad(inter, 1)), m)


def corpus_frontiere():
    """Deux macrocells d'interieur IDENTIQUE, dont une seule porte une cellule
    vivante juste au-dela de sa frontiere droite (la cellule temoin)."""
    g = np.zeros((64, 64), dtype=bool)
    g[8:10, 14:16] = True       # macrocell A (rows 8-11, cols 12-15) : bloc au bord droit
    g[8:10, 46:48] = True       # macrocell B (rows 8-11, cols 44-47) : bloc identique
    g[8, 48] = True             # la cellule temoin, JUSTE au-dela de la frontiere de B
    g[40:43, 8:11] = glider     # deux gliders isoles pour habiller la grille
    g[40:43, 40:43] = glider
    return g


# --------------------------------------------------------------------------- #
#  CELL 10 — recollement sain / casse                                          #
# --------------------------------------------------------------------------- #
def predire_recolle(g, m, marge, memo, stats):
    """Un pas par macrocell m x m alignee. marge>0 : cle = patch (interieur +
    marge) -- recollement sain. marge=0 : cle = interieur seul, valeur
    memorisee calculee comme si la macrocell etait isolee -- recollement CASSE."""
    H, W = g.shape
    pred = np.zeros_like(g, dtype=bool)
    gp = np.pad(g, marge)     # bord mort explicite : les patchs sont toujours pleins
    g1 = np.pad(g, 1)         # contexte reel, pour l'instrument de collision
    for i in range(0, H, m):
        for j in range(0, W, m):
            inter = g[i:i+m, j:j+m]
            if marge > 0:
                patch = gp[i:i+m+2*marge, j:j+m+2*marge]
                cle = patch.tobytes()
                if cle in memo:
                    stats["transports"] += 1
                    pred[i:i+m, j:j+m] = memo[cle]
                    if not np.array_equal(memo[cle], valeur_locale(patch, m)):
                        stats["transports_faux"] += 1
                else:
                    val = valeur_locale(patch, m)
                    memo[cle] = val
                    pred[i:i+m, j:j+m] = val
            else:
                cle = inter.tobytes()
                if cle in memo:
                    stats["transports"] += 1
                    pred[i:i+m, j:j+m] = memo[cle]
                    veritable = valeur_locale(g1[i:i+m+2, j:j+m+2], m)
                    if not np.array_equal(memo[cle], veritable):
                        stats["transports_faux"] += 1
                else:
                    val = valeur_isolee(inter, m)
                    memo[cle] = val
                    pred[i:i+m, j:j+m] = val
    return pred


def experience(g0, m, marge, T):
    """T pas : la grille AVANCE SUR LA VERITE (les erreurs ne se composent pas,
    on mesure le recollement, pas sa propagation), la memo persiste."""
    g = g0.copy()
    memo = {}
    stats = {"transports": 0, "transports_faux": 0, "divergences": 0, "etapes_fausses": 0}
    profit = 0
    premiere = None
    for t in range(T):
        verite = pas_suivant(g)
        pred = predire_recolle(g, m, marge, memo, stats)
        d = int((pred != verite).sum())
        if d:
            stats["divergences"] += d
            stats["etapes_fausses"] += 1
            if premiere is None:
                premiere = t + 1
            profit += abs(int(pred.sum()) - int(verite.sum()))
        g = verite
    stats["cles"] = len(memo)
    stats["premiere_divergence"] = premiere
    return stats, profit


def soupe(seed: int, n: int = 64, d: float = 0.35) -> np.ndarray:
    """Soupe du carnet : `np.random.default_rng(seed).random((64, 64)) < 0.35`."""
    return np.random.default_rng(seed).random((n, n)) < d


# --------------------------------------------------------------------------- #
#  CONSTRUCTIONS DE MESURE (etape D) — pas du carnet, pas de la PR             #
# --------------------------------------------------------------------------- #
def experience_trace(g0, m, T):
    """Course de reference (marge 0) avec trace par ouvert et par pas.

    Rend (stats, profit, cumdiv, keys, faux_keys, trace) ou :
      cumdiv[bi,bj] = somme sur les pas des cellules divergentes de l'ouvert (bi,bj) ;
      trace[t][bi,bj] = cellules divergentes de l'ouvert au pas t+1 ;
      bad_keys = ensemble des cles ayant servi un transport faux ;
      key_div = dictionnaire cle -> cellules divergentes cumulees (toutes occurrences) ;
      key_faux = dictionnaire cle -> nombre de transports faux.
    Les predictions sont celles de `predire_recolle` (aucune reecriture).
    """
    g = g0.copy()
    memo = {}
    stats = {"transports": 0, "transports_faux": 0, "divergences": 0, "etapes_fausses": 0}
    profit = 0
    premiere = None
    nb = g0.shape[0] // m
    cumdiv = np.zeros((nb, nb), dtype=np.int64)
    trace = []
    bad_keys: Set[bytes] = set()
    key_div: Dict[bytes, int] = {}
    key_faux: Dict[bytes, int] = {}
    seen: Set[bytes] = set()   # cles deja rencontrees dans l'ordre de balayage de la memo
    for t in range(T):
        verite = pas_suivant(g)
        pred = predire_recolle(g, m, 0, memo, stats)
        dmap = (pred != verite)
        d = int(dmap.sum())
        # Attribution par ouvert : cle = interieur. Un ouvert est un transport ssi sa cle
        # avait deja ete rencontree plus tot dans l'ordre de balayage (pas precedents ou
        # plus tot dans le meme pas) : la memo ne retient que des valeurs isolees, fonctions
        # de la seule cle.
        g1 = np.pad(g, 1)
        per_open = np.zeros((nb, nb), dtype=np.int64)
        for bi in range(nb):
            for bj in range(nb):
                i, j = bi * m, bj * m
                dv = int(dmap[i:i+m, j:j+m].sum())
                per_open[bi, bj] = dv
                cumdiv[bi, bj] += dv
                cle = g[i:i+m, j:j+m].tobytes()
                if cle in seen:
                    veritable = valeur_locale(g1[i:i+m+2, j:j+m+2], m)
                    if not np.array_equal(memo[cle], veritable):
                        key_faux[cle] = key_faux.get(cle, 0) + 1
                        bad_keys.add(cle)
                seen.add(cle)
                if dv:
                    key_div[cle] = key_div.get(cle, 0) + dv
        trace.append(per_open)
        if d:
            stats["divergences"] += d
            stats["etapes_fausses"] += 1
            if premiere is None:
                premiere = t + 1
            profit += abs(int(pred.sum()) - int(verite.sum()))
        g = verite
    stats["cles"] = len(memo)
    stats["premiere_divergence"] = premiere
    return stats, profit, cumdiv, bad_keys, key_div, key_faux, trace


def predire_recolle_amend(g, m, memo, stats, amended, write_through=False):
    """Marge 0, SAUF les ouverts de `amended` (ensemble de (i, j)) : "cle amendee" --
    l'ouvert porte sa frontiere (patch marge 1), valeur = valeur_locale (recollement
    exact). Par defaut HORS memo partagee (ni lecture ni ecriture). Avec
    `write_through=True`, l'ouvert amende ecrit comme la reference sa valeur isolee
    sous la cle d'interieur si celle-ci est absente (variante de sensibilite)."""
    H, W = g.shape
    pred = np.zeros_like(g, dtype=bool)
    g1 = np.pad(g, 1)
    for i in range(0, H, m):
        for j in range(0, W, m):
            if (i, j) in amended:
                pred[i:i+m, j:j+m] = valeur_locale(g1[i:i+m+2, j:j+m+2], m)
                if write_through:
                    cle = g[i:i+m, j:j+m].tobytes()
                    if cle not in memo:
                        memo[cle] = valeur_isolee(g[i:i+m, j:j+m], m)
                continue
            inter = g[i:i+m, j:j+m]
            cle = inter.tobytes()
            if cle in memo:
                stats["transports"] += 1
                pred[i:i+m, j:j+m] = memo[cle]
                veritable = valeur_locale(g1[i:i+m+2, j:j+m+2], m)
                if not np.array_equal(memo[cle], veritable):
                    stats["transports_faux"] += 1
            else:
                val = valeur_isolee(inter, m)
                memo[cle] = val
                pred[i:i+m, j:j+m] = val
    return pred


def experience_amend(g0, m, T, amended, write_through=False):
    """`experience` (marge 0) avec un ensemble d'ouverts amendes fixe sur toute la course."""
    g = g0.copy()
    memo = {}
    stats = {"transports": 0, "transports_faux": 0, "divergences": 0, "etapes_fausses": 0}
    profit = 0
    premiere = None
    resid_amended = 0
    for t in range(T):
        verite = pas_suivant(g)
        pred = predire_recolle_amend(g, m, memo, stats, amended, write_through=write_through)
        dmap = pred != verite
        d = int(dmap.sum())
        for (i, j) in amended:
            resid_amended += int(dmap[i:i+m, j:j+m].sum())
        if d:
            stats["divergences"] += d
            stats["etapes_fausses"] += 1
            if premiere is None:
                premiere = t + 1
            profit += abs(int(pred.sum()) - int(verite.sum()))
        g = verite
    stats["cles"] = len(memo)
    stats["premiere_divergence"] = premiere
    return stats, profit, resid_amended


def open_of_index(idx: int, m: int = M, n_per_row: int = 16) -> Tuple[int, int]:
    """Index row-major d'un ouvert (0..255) -> position (i, j) de son coin."""
    return ((idx // n_per_row) * m, (idx % n_per_row) * m)


def experience_amend_keys(g0, m, T, keyset, write_through=False):
    """Variante « niveau fibre » : TOUTE occurrence (position, pas) dont l'interieur est
    une cle de `keyset` porte sa frontiere (recollement exact, hors memo partagee)."""
    g = g0.copy()
    memo = {}
    stats = {"transports": 0, "transports_faux": 0, "divergences": 0, "etapes_fausses": 0}
    profit = 0
    premiere = None
    for t in range(T):
        verite = pas_suivant(g)
        amended = set()
        for i in range(0, g.shape[0], m):
            for j in range(0, g.shape[1], m):
                if g[i:i+m, j:j+m].tobytes() in keyset:
                    amended.add((i, j))
        pred = predire_recolle_amend(g, m, memo, stats, amended, write_through=write_through)
        d = int((pred != verite).sum())
        if d:
            stats["divergences"] += d
            stats["etapes_fausses"] += 1
            if premiere is None:
                premiere = t + 1
            profit += abs(int(pred.sum()) - int(verite.sum()))
        g = verite
    stats["cles"] = len(memo)
    stats["premiere_divergence"] = premiere
    return stats, profit


def slice_step(g_state, m, amended=None):
    """Tranche statique : UN etat, UN pas de prediction (marge 0, memo vide), verdict.
    Rend (div_total, per_open[16,16], resid_amendes)."""
    amended = amended or set()
    verite = pas_suivant(g_state)
    memo = {}
    stats = {"transports": 0, "transports_faux": 0, "divergences": 0, "etapes_fausses": 0}
    pred = predire_recolle_amend(g_state, m, memo, stats, amended)
    dmap = pred != verite
    nb = g_state.shape[0] // m
    per_open = np.zeros((nb, nb), dtype=np.int64)
    for bi in range(nb):
        for bj in range(nb):
            i, j = bi * m, bj * m
            per_open[bi, bj] = int(dmap[i:i+m, j:j+m].sum())
    return int(dmap.sum()), per_open
