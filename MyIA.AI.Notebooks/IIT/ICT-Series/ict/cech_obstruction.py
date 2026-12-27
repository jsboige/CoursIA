"""Diagnostic affine historique des proxys ICT (#7744), pas une classe de Čech.

Les colonnes sont observées ensemble : leur loi empirique jointe existe déjà.
La régression dirigée entre deux colonnes n'est pas une restriction de faisceau.
La fermer par changement de signe rend le score dépendant de l'ordre. Même
pour une 1-cochaîne alternée r, δr serait exact, donc de classe nulle en H².
Le quotient de deux normes ne calcule pas un quotient cohomologique.

Pour auditer une triade, utiliser affine_order_audit. Les fonctions historiques
conservent leurs noms et résultats pour le rejeu de ICT-15d et des expériences
à ordre fixé. Pour trois lois binaires observées dans des contextes distincts,
voir binary_triangle.extend_binary_triangle. Aucun passage automatique des
signaux à ces lois : le protocole de mesure doit justifier les contextes.
"""

from __future__ import annotations

from itertools import permutations
from typing import Any, Callable, Dict, List, Mapping, Sequence

import numpy as np

# Proxy callable : (états d'une fenêtre, n_symbols) -> scalaire.
# Même signature que ict.meta_proxy.ProxyFn.
ProxyFn = Callable[[Sequence[int], int], float]


# --------------------------------------------------------------------------- #
#  1. Sections locales : un proxy par fenêtre                                   #
# --------------------------------------------------------------------------- #
def proxy_sections(
    states: Sequence[int],
    n_symbols: int,
    window_size: int,
    proxies: Mapping[str, ProxyFn],
) -> Dict[str, np.ndarray]:
    """Calcule la section locale de chaque proxy (valeur par fenêtre).

    Découpe ``states`` en fenêtres contiguës de ``window_size`` transitions
    (donc ``window_size + 1`` états) et évalue chaque proxy sur chaque
    fenêtre. Renvoie ``{nom_proxy: array[float]}`` de longueur
    ``n_windows``.

    Paramètres
    ----------
    states : trajectoire discrète (labels entiers dans ``[0, n_symbols)``).
    n_symbols : taille du vocabulaire.
    window_size : nombre de transitions par fenêtre (>= 1).
    proxies : dict ``{nom: callable}``. Au moins 2 proxys requis pour qu'un
        recouvrement ait un sens ; 3 pour une somme triple.

    Notes
    -----
    Les fenêtres sont non-recouvrantes (découpage contigu) : c'est le choix
    le plus sobre pour un « candidat » -- un découpage glissant produirait
    des sections corrélées par construction, masquant l'obstruction.
    """
    if n_symbols < 2:
        raise ValueError(f"n_symbols >= 2 requis (recu {n_symbols}).")
    if window_size < 1:
        raise ValueError(f"window_size >= 1 requis (recu {window_size}).")
    if len(proxies) < 2:
        raise ValueError(
            f">= 2 proxys requis pour un recouvrement (recu {len(proxies)})."
        )
    states_arr = np.asarray([int(s) for s in states], dtype=int)
    if states_arr.size < window_size + 1:
        raise ValueError(
            f"trajectoire trop courte ({states_arr.size} etats) pour "
            f"window_size={window_size} (>= {window_size + 1} requis)."
        )

    step = window_size  # fenêtres contiguës
    starts = np.arange(0, states_arr.size - window_size, step)
    sections: Dict[str, np.ndarray] = {}
    for name, fn in proxies.items():
        vals = np.empty(starts.size, dtype=float)
        for k, s0 in enumerate(starts):
            window = states_arr[s0 : s0 + window_size + 1]
            vals[k] = float(fn(window.tolist(), n_symbols))
        sections[name] = vals
    return sections


def normalize_sections(
    sections: Mapping[str, np.ndarray],
) -> Dict[str, np.ndarray]:
    """Centré-réduit chaque section (retire niveau + échelle bruts).

    C'est l'opération clé #7744 : on ne compare PAS les niveaux bruts (ce que
    fait Phase Zéro) mais la **structure relative** de chaque section. La
    moyenne retire le niveau (l'« échelle globale »), la norme retire
    l'amplitude. Ce qui reste est le *motif* de la section -- comparable
    entre proxys d'échelles différentes.
    """
    out: Dict[str, np.ndarray] = {}
    for name, s in sections.items():
        s = np.asarray(s, dtype=float)
        mu = s.mean()
        sigma = s.std()
        if sigma < 1e-12:
            # Section constante (proxy insensible aux fenêtres) -> vecteur 0.
            # Il n'y a pas de « structure relative » à comparer ; on laisse 0
            # mais le résidu inverse peut être non nul.
            out[name] = np.zeros_like(s)
        else:
            out[name] = (s - mu) / sigma
    return out


def effective_dimensionality(
    sections: Mapping[str, np.ndarray],
    *,
    normalize: bool = True,
) -> Dict[str, float]:
    """Spectre des colonnes et nombre de valeurs >= 10 % du maximum.

    Mesure de forme, pas de dimension intrinsèque ni de cohomologie.
    Par exemple x, x³ et x⁵ peuvent être linéairement indépendants tout en
    étant déterminés par le même scalaire. Le plancher numérique historique
    de 1e-12 rend le rang non interprétable sur une matrice nulle.
    """
    secs = normalize_sections(sections) if normalize else dict(sections)
    if not secs:
        return {"s1": 0.0, "s2": 0.0, "s3": 0.0, "s2_over_s1": 0.0, "effective_rank": 0}
    M = np.vstack([np.asarray(secs[k], dtype=float) for k in secs])
    s = np.linalg.svd(M, compute_uv=False)
    s = np.maximum(s, 1e-12)
    s1 = float(s[0])
    s2 = float(s[1]) if len(s) > 1 else 0.0
    s3 = float(s[2]) if len(s) > 2 else 0.0
    rank_floor = 0.1  # une valeur < 10% de s1 = négligeable.
    eff_rank = int(np.sum(s >= rank_floor * s1))
    return {
        "s1": s1,
        "s2": s2,
        "s3": s3,
        "s2_over_s1": s2 / s1,
        "effective_rank": eff_rank,
    }


# --------------------------------------------------------------------------- #
#  2. Résidu de régression affine par paire        #
# --------------------------------------------------------------------------- #
def transport_residual(
    s_i: np.ndarray,
    s_j: np.ndarray,
) -> Dict[str, Any]:
    """Résidu dirigé de la régression affine de i sur j, norme RMS et cosinus.

    Le résidu inverse n'est généralement pas son opposé. Une corrélation
    nulle ne suffit pas à établir l'indépendance.
    """
    s_i = np.asarray(s_i, dtype=float)
    s_j = np.asarray(s_j, dtype=float)
    if s_i.shape != s_j.shape:
        raise ValueError(
            f"sections de formes differentes : {s_i.shape} vs {s_j.shape}"
        )
    if s_i.size < 2:
        raise ValueError(f">= 2 fenêtres requis pour un ajustement affine.")

    # Moindres carrés : a = cov(i,j)/var(j), b = mean(i) - a*mean(j).
    var_j = s_j.var()
    if var_j < 1e-12:
        # s_j constant après normalisation -> pas de relation affine définie.
        # Le résidu = s_i lui-même (rien n'est expliqué par s_j).
        a = 0.0
        b = float(s_i.mean())
    else:
        a = float(np.mean((s_i - s_i.mean()) * (s_j - s_j.mean())) / var_j)
        b = float(s_i.mean() - a * s_j.mean())
    residual = s_i - (a * s_j + b)
    norm = float(np.sqrt(np.mean(residual ** 2)))
    # Cosinus de similarité structurelle (sur les centrés).
    ci = s_i - s_i.mean()
    cj = s_j - s_j.mean()
    denom = np.sqrt(np.mean(ci ** 2)) * np.sqrt(np.mean(cj ** 2))
    cosine = float(np.mean(ci * cj) / denom) if denom > 1e-12 else 0.0
    return {"residual": residual, "a": a, "b": b, "norm": norm, "cosine": cosine}


# --------------------------------------------------------------------------- #
#  3. Somme signée historique par triplet                 #
# --------------------------------------------------------------------------- #
def holonomy(
    r_ij: np.ndarray,
    r_jk: np.ndarray,
    r_ki: np.ndarray,
) -> Dict[str, float]:
    """Somme signée historique : RMS, maximum absolu et part du signe dominant.

    Le nom est conservé pour le rejeu, sans hypothèse de transport inversible.
    """
    r_ij = np.asarray(r_ij, dtype=float)
    r_jk = np.asarray(r_jk, dtype=float)
    r_ki = np.asarray(r_ki, dtype=float)
    h = r_ij + r_jk + r_ki
    rms = float(np.sqrt(np.mean(h ** 2)))
    max_abs = float(np.max(np.abs(h))) if h.size else 0.0
    # Sign-consistency : stabilité du signe (une obstruction a un signe
    # dominant ; un résidu de bruit oscille autour de 0).
    if h.size:
        pos = float(np.mean(h > 1e-9))
        neg = float(np.mean(h < -1e-9))
        sign_consistency = max(pos, neg)
    else:
        sign_consistency = 0.0
    return {
        "holonomy": rms,
        "max_abs": max_abs,
        "sign_consistency": sign_consistency,
    }


# --------------------------------------------------------------------------- #
#  4. Score et étiquette historiques                                #
# --------------------------------------------------------------------------- #
def cech_obstruction_class(
    sections: Mapping[str, np.ndarray],
    *,
    normalize: bool = True,
) -> Dict[str, Any]:
    """Rejouer le score historique dans l'ordre d'insertion des colonnes.

    Les clés coboundary et cocycle désignent des normes de résidus et de
    sommes signées. Leur rapport n'est ni une fraction expliquée ni une
    classe. Pour comparer une triade sans choisir d'ordre : affine_order_audit.
    """
    secs = normalize_sections(sections) if normalize else dict(sections)
    names = list(secs.keys())
    n = len(names)

    pairwise: Dict[tuple, float] = {}
    residuals: Dict[tuple, np.ndarray] = {}
    for a in range(n):
        for b in range(a + 1, n):
            ij = (names[a], names[b])
            res = transport_residual(secs[names[a]], secs[names[b]])
            pairwise[ij] = res["norm"]
            residuals[ij] = res["residual"]
    mean_coboundary = float(np.mean(list(pairwise.values()))) if pairwise else 0.0

    triples: Dict[tuple, float] = {}
    sign_cons: List[float] = []
    if n >= 3:
        for a in range(n):
            for b in range(a + 1, n):
                for c in range(b + 1, n):
                    ijk = (names[a], names[b], names[c])
                    r_ab = residuals[(names[a], names[b])]
                    r_bc = residuals[(names[b], names[c])]
                    # Convention historique, pas la régression inverse.
                    r_ca = -residuals[(names[a], names[c])]
                    h = holonomy(r_ab, r_bc, r_ca)
                    triples[ijk] = h["holonomy"]
                    sign_cons.append(h["sign_consistency"])
    mean_cocycle = float(np.mean(list(triples.values()))) if triples else 0.0
    sign_consistency = float(np.mean(sign_cons)) if sign_cons else 0.0

    eps = 1e-12
    obstruction_ratio = mean_cocycle / (mean_coboundary + eps)
    dim = effective_dimensionality(secs, normalize=False)  # déjà normalisées.

    return {
        "n_proxies": n,
        "n_windows": int(len(next(iter(secs.values())))) if secs else 0,
        "pairwise_residuals": pairwise,
        "mean_coboundary": mean_coboundary,
        "triple_holonomies": triples,
        "mean_cocycle": mean_cocycle,
        "obstruction_ratio": obstruction_ratio,
        "sign_consistency": sign_consistency,
        "effective_rank": dim["effective_rank"],
        "s2_over_s1": dim["s2_over_s1"],
    }


def cech_obstruction_verdict(
    report: Mapping[str, Any],
    *,
    cocycle_floor: float = 0.05,
    ratio_floor: float = 0.05,
    sign_floor: float = 0.5,
) -> str:
    """Étiquette historique sur un score ordonné, pas un test de recollement.

    TRIVIAL : somme ou rapport sous le seuil inclus ; INCONCLUSIVE : moins
    de trois colonnes ou signe insuffisant ; NON_TRIVIAL : autres cas.
    Le seuil de signe de 0,5 est automatiquement atteint en l'absence de
    zéros sur un triplet : ce n'est pas une preuve de stabilité.
    """
    if report["n_proxies"] < 3:
        return "INCONCLUSIVE"
    cocycle = float(report["mean_cocycle"])
    ratio = float(report["obstruction_ratio"])
    sign = float(report["sign_consistency"])
    if cocycle <= cocycle_floor or ratio <= ratio_floor:
        return "TRIVIAL"
    if sign < sign_floor:
        return "INCONCLUSIVE"
    return "NON_TRIVIAL"


# --------------------------------------------------------------------------- #
#  5. Banc d'essai falsifiable (protocole #7744)                                #
# --------------------------------------------------------------------------- #
def affine_order_audit(sections: Mapping[str, np.ndarray]) -> dict[str, Any]:
    """Étendue des six relectures historiques d'un triplet, sans vote.

    Invariant par réordonnancement, pas par transformation des signaux.
    Même un verdict stable ne démontre ni unicité ni incompatibilité.
    """
    if len(sections) != 3:
        raise ValueError("Trois colonnes sont requises")
    arrays = {k: np.asarray(v, dtype=float) for k, v in sections.items()}
    if len({v.shape for v in arrays.values()}) != 1 or any(
        v.ndim != 1 or v.size < 2 or not np.isfinite(v).all() for v in arrays.values()
    ):
        raise ValueError("Séries finies de même longueur, au moins deux fenêtres")
    reports = [
        cech_obstruction_class({name: arrays[name] for name in order})
        for order in permutations(arrays)
    ]
    ratios = [r["obstruction_ratio"] for r in reports]
    verdicts = sorted({cech_obstruction_verdict(r) for r in reports})
    return {
        "ratio_range": (min(ratios), max(ratios)),
        "legacy_verdicts": verdicts,
        "verdict_order_sensitive": len(verdicts) > 1,
    }


def cech_obstruction_test(
    n_windows: int = 60,
    seed: int = 0,
) -> Dict[str, Any]:
    """Rejeu historique : trois lectures affines puis deux signaux et leur somme.

    Les deux bancs admettent une loi jointe par construction. Les étiquettes
    distinguent ici des formes de signaux, pas l'existence de cette loi.
    """
    rng = np.random.default_rng(seed)

    # --- Banc affine (1D) : 3 proxys = a*latent + b. ---
    latent = rng.standard_normal(n_windows)
    affine_sections = {
        "A": 2.5 * latent + 10.0,
        "B": -0.8 * latent - 3.0,
        "C": 1.3 * latent + 7.0,
    }
    rep_aff = cech_obstruction_class(affine_sections)
    verdict_aff = cech_obstruction_verdict(rep_aff)

    # --- Banc multi-dimensionnel (>=2D) : 2 latents indépendants. ---
    x = rng.standard_normal(n_windows)
    y = rng.standard_normal(n_windows)
    multi_sections = {
        "A": x,
        "B": y,
        "C": x + y,  # mélange : vit dans le plan (x,y), pas sur une droite.
    }
    rep_mul = cech_obstruction_class(multi_sections)
    verdict_mul = cech_obstruction_verdict(rep_mul)

    passes = verdict_aff == "TRIVIAL" and verdict_mul == "NON_TRIVIAL"
    return {
        "affine_s2_over_s1": rep_aff["s2_over_s1"],
        "affine_coboundary": rep_aff["mean_coboundary"],
        "affine_verdict": verdict_aff,
        "multi_s2_over_s1": rep_mul["s2_over_s1"],
        "multi_coboundary": rep_mul["mean_coboundary"],
        "multi_effective_rank": rep_mul["effective_rank"],
        "affine_cocycle": rep_aff["mean_cocycle"],
        "affine_sign_consistency": rep_aff["sign_consistency"],
        "multi_cocycle": rep_mul["mean_cocycle"],
        "multi_sign_consistency": rep_mul["sign_consistency"],
        "multi_verdict": verdict_mul,
        "passes": 1.0 if passes else 0.0,
    }


__all__ = [
    "affine_order_audit",
    "ProxyFn",
    "proxy_sections",
    "normalize_sections",
    "effective_dimensionality",
    "transport_residual",
    "holonomy",
    "cech_obstruction_class",
    "cech_obstruction_verdict",
    "cech_obstruction_test",
]
