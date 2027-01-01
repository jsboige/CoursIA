"""Fleche du temps, production d'entropie et reversibilisation (ICT-18, strate 5 Epic #4588).

La **reversibilisation** est l'idee fondatrice d'ICT que le cadrage panoramique
de la serie pointait sans l'outiller : une trajectoire qui developpe une
competence "gratuite" (for free), non prevue par le mecanisme programme, est
precisement ce qu'un processus **a l'equilibre / reversible** ne peut PAS
produire. L'emergence a une **signature thermodynamique** : elle brise la
symetrie temporelle.

L'ancrage theorique est explicite (Fridman # Levin, entretien sur les algorithmes
de tri, ~2024-2025, https://lexfridman.com/) : Levin y est fascine par
l'emergence, dans un tri, d'un **mecanisme algorithmique non programme** -- un
travail supplementaire *for free* qui va "dans le sens d'une reversibilisation".
ICT-3 (``RobustnessDelayedGratification``) demontre exactement cette competence
*for free* en strate 1 (tri auto-organise de Zhang, Goldstein & Levin).
ICT-18 fournit **l'instrument de mesure** : forcer une trajectoire a devenir
reversible et mesurer **ce qu'on perd** revele la quantite d'agentivite / de
calcul emergent qu'elle portait.

Trois concepts thermodynamiquement relies :

  - **Detailed balance** : une chaine de Markov satisfait la propriete de
    bilan detaille ssi ``pi_i * P[i, j] = pi_j * P[j, i]`` pour tous i, j
    (avec ``pi`` la distribution stationnaire). C'est la condition de
    reversibilite microscopique : chaque transition est equilibree par sa
    reverse.
  - **Production d'entropie** : ``sigma = 1/2 sum_{i,j} (pi_i*P[i,j] - pi_j*P[j,i])
    * log(pi_i*P[i,j] / pi_j*P[j,i]) >= 0``. Egale a 0 ssi detailed balance,
    strictement positive sinon. C'est la **fleche du temps** au sens
    thermodynamique (Crooks, Seifert).
  - **Reversibilisee** : projection d'une chaine irreversible sur le cône des
    chaines reversibles (moyenne symmetrique ``(P + P_tilde) / 2`` ou
    construction detailed-balance ``P^rev[i,j] = (pi_i*P[i,j] + pi_j*P[j,i]) /
    (2*pi_i)``). Perte mesuree = ``dist(P, P_reversible)``.

Approximation pratique : on estime la matrice de transition ``P`` depuis une
sequence d'etats discrets ``states`` (liste d'entiers ou de labels hachables)
par comptage des paires (i, j) sur une fenetre glissante ; on en extrait la
distribution stationnaire ``pi`` ; puis on evalue les trois quantites ci-dessus.

Numpy uniquement, comme le reste du package leger ``ict``. Aucun GPU requis
(garanti GPU-free, mandat user 2026-07-04).
"""

from __future__ import annotations

from typing import Dict, List, Sequence, Tuple

import numpy as np


# --------------------------------------------------------------------------- #
#  Estimation de la matrice de transition                                      #
# --------------------------------------------------------------------------- #


def transition_matrix(
    states: Sequence,
    n_symbols: int,
    laplace_smoothing: float = 1e-9,
) -> np.ndarray:
    """Matrice de transition ``P`` (markovienne d'ordre 1) estimee par comptage.

    ``P[i, j] = P(X_{t+1} = j | X_t = i)`` est obtenue en comptant les
    paires successives dans ``states`` et en normalisant par ligne. Un
    *Laplace smoothing* (defaut ``1e-9``) evite les lignes a zero qui
    casseraient la diagonalisation (vecteur propre gauche) et le logarithme
    dans ``entropy_production`` sans changer substantiellement les resultats.

    Parametres :
      - ``states`` : sequence d'etats (entiers ou labels). Si les labels ne
        sont pas des entiers, ils sont encodes en ``range(n_symbols)`` par
        l'appelant (``compare_*`` le fait automatiquement).
      - ``n_symbols`` : taille du vocabulaire ``k``.
      - ``laplace_smoothing`` : ajout de cette quantite a chaque compte avant
        normalisation (evite zero absolu).

    Retourne une matrice carree numpy de forme ``(n_symbols, n_symbols)``.
    Les lignes somment a 1 (distribution conditionnelle). Les etats non
    observes obtiennent une distribution uniforme via le smoothing.
    """
    states = [int(s) for s in states]
    P = np.full((n_symbols, n_symbols), laplace_smoothing, dtype=float)
    for s, t in zip(states[:-1], states[1:]):
        if 0 <= s < n_symbols and 0 <= t < n_symbols:
            P[s, t] += 1.0
    # Normalisation par ligne.
    row_sums = P.sum(axis=1, keepdims=True)
    return P / row_sums


def encode_states(states: Sequence) -> Tuple[np.ndarray, Dict]:
    """Encode une sequence de labels en entiers 0..k-1 (et garde le mapping inverse).

    Si les labels sont deja des entiers dans ``0..k-1``, le mapping est trivial.

    Retourne ``(encoded_array, mapping)`` ou ``mapping`` est un dict
    ``label -> int`` (utiliser ``{v: k for k, v in mapping.items()}`` pour
    decoder).
    """
    unique = sorted({s for s in states})
    mapping = {s: i for i, s in enumerate(unique)}
    encoded = np.array([mapping[s] for s in states], dtype=int)
    return encoded, mapping


# --------------------------------------------------------------------------- #
#  Distribution stationnaire                                                   #
# --------------------------------------------------------------------------- #

REFUS_STATIONNAIRE_CODES = (
    "CLASSES_FERMEES_MULTIPLES",
    "RESIDU_MAX_DEPASSE",
)


class StationaryDistributionError(Exception):
    """Refus de rendre une loi stationnaire non valide (issue #30915).

    Meme doctrine que ``RefusDeMesure`` (:mod:`ict.argumentation`) : un refus
    ne rend AUCUN vecteur, la ou l'ancien code rendait en silence le dernier
    itere d'une iteration non convergee (l'etoile periodique rendait la
    uniforme, avec un residu de 0.33). Deux codes :

      - ``CLASSES_FERMEES_MULTIPLES`` : la chaine possede plusieurs classes
        fermees, la loi stationnaire n'est pas unique (le simplexe des
        melanges des lois propres des classes) et aucune convention
        explicite n'a ete demandee via ``closed_class_policy`` ;
      - ``RESIDU_MAX_DEPASSE`` : apres ``max_iter`` iterations de la marche
        paresseuse, le residu stationnaire vrai depasse ``max_residual`` et
        la resolution lineaire directe ne valide pas mieux -- l'appelant
        recevrait un vecteur qui n'est pas une loi stationnaire.
    """

    def __init__(self, code: str, raison: str = ""):
        if code not in REFUS_STATIONNAIRE_CODES:
            raise ValueError(
                f"code de refus inconnu : {code!r} ({REFUS_STATIONNAIRE_CODES})"
            )
        self.code = code
        super().__init__(f"[{code}] {raison}")


def _tarjan_scc(n: int, successors: List[List[int]]) -> List[List[int]]:
    """Composantes fortement connexes du graphe (Tarjan iteratif).

    ``successors[i]`` : liste des successeurs du sommet ``i``. Retourne une
    liste de listes d'indices, une par composante fortement connexe. Iteratif
    (pas de recursion) pour rester sur des graphes profonds sans limite.
    """
    index: List[int] = [-1] * n
    low: List[int] = [0] * n
    on_stack = [False] * n
    stack: List[int] = []
    counter = 0
    comps: List[List[int]] = []
    for root in range(n):
        if index[root] != -1:
            continue
        # Pile de travail : (sommet, position du prochain successeur a explorer).
        work = [(root, 0)]
        while work:
            v, pos = work.pop()
            if pos == 0:
                index[v] = counter
                low[v] = counter
                counter += 1
                stack.append(v)
                on_stack[v] = True
            descend = False
            while pos < len(successors[v]):
                w = successors[v][pos]
                pos += 1
                if index[w] == -1:
                    work.append((v, pos))
                    work.append((w, 0))
                    descend = True
                    break
                if on_stack[w]:
                    low[v] = min(low[v], index[w])
            if descend:
                continue
            # Sommet complet : racine de composante si low == index.
            if low[v] == index[v]:
                comp: List[int] = []
                while True:
                    w = stack.pop()
                    on_stack[w] = False
                    comp.append(w)
                    if w == v:
                        break
                comps.append(comp)
            if work:
                parent = work[-1][0]
                low[parent] = min(low[parent], low[v])
    return comps


def closed_classes(P: np.ndarray) -> List[np.ndarray]:
    """Classes fermees de la chaine : composantes fortement connexes sans arc sortant.

    Une **classe fermee** est un ensemble d'etats fortement connexes dont
    aucun arc du support de ``P`` (``P[i, j] > 0``) ne sort vers l'exterieur.
    Toute chaine finie possede au moins une classe fermee. La loi
    stationnaire est **unique ssi il y en a une seule** (les etats hors de
    la classe sont transitoires, masse asymptotique nulle) ; sinon
    l'ensemble des lois stationnaires est le simplexe des melanges des lois
    propres des classes, et ``stationary_distribution`` refuse par defaut
    plutot que de rendre un vecteur arbitraire.

    Cas typique de la serie (strate 6 du capstone d'argumentation) : la TPM
    poolee de deux AF distincts porte deux classes fermees disjointes (une
    par AF) -- la pooling de chaines independantes cree la non-unicite.

    Parametres :
      - ``P`` : matrice carree (lignes sommant a 1 pour l'interpretation
        markovienne ; la detection porte sur le support seul).

    Retourne la liste des classes fermees, chacune en ``np.ndarray`` d'indices
    croissants, triees par plus petit indice membre.
    """
    P = np.asarray(P, dtype=float)
    if P.ndim != 2 or P.shape[0] == 0 or P.shape[0] != P.shape[1]:
        raise ValueError(f"P doit etre carree k x k (k>0), recu shape={P.shape}")
    k = P.shape[0]
    support = P > 0.0
    successors: List[List[int]] = [
        [j for j in range(k) if support[i, j]] for i in range(k)
    ]
    classes: List[np.ndarray] = []
    for comp in _tarjan_scc(k, successors):
        mask = np.zeros(k, dtype=bool)
        mask[comp] = True
        outside = np.where(~mask)[0]
        has_exit = bool(support[np.ix_(mask, outside)].any()) if outside.size else False
        if not has_exit:
            classes.append(np.array(sorted(comp), dtype=int))
    classes.sort(key=lambda c: int(c[0]))
    return classes


def _stationary_residual(L: np.ndarray, pi: np.ndarray) -> float:
    """Residu stationnaire vrai ``0.5 * ||pi L - pi||_1`` (``pi`` colonne)."""
    return 0.5 * float(np.sum(np.abs(L.T @ pi - pi)))


def _direct_stationary(L: np.ndarray) -> np.ndarray:
    """Resolution lineaire directe de ``pi L = pi`` avec ``sum(pi) = 1``.

    Systeme surdetermine resolu en moindres carres (dimensions petites,
    typiques de la serie) : ``[L^T - I ; 1^T] pi = [0 ; 1]``. Le vecteur est
    clippe a zero puis renormalise ; sa VALIDATION par le residu reste a la
    charge de l'appelant (cette fonction ne garantit rien sur une matrice
    non stochastique).
    """
    k = L.shape[0]
    A = np.vstack([L.T - np.eye(k), np.ones((1, k))])
    b = np.zeros(k + 1, dtype=float)
    b[k] = 1.0
    sol, _, _, _ = np.linalg.lstsq(A, b, rcond=None)
    pi = np.clip(sol, 0.0, None)
    s = float(pi.sum())
    if s <= 0.0:
        raise StationaryDistributionError(
            "RESIDU_MAX_DEPASSE",
            "resolution directe : aucune masse positive (P non stochastique ?)",
        )
    return pi / s


def _solve_single_closed(
    P: np.ndarray, tol: float, max_iter: int, max_residual: float
) -> np.ndarray:
    """Loi stationnaire d'une chaine a UNE classe fermee (coeur numerique).

    1. Marche paresseuse ``L = (I + P) / 2`` : meme loi stationnaire que
       ``P`` mais aperiodique (chaque etat porte une boucle ``>= 1/2``), donc
       convergente meme quand ``P`` est periodique (l'etoile de periode 2
       converge vers sa vraie loi au lieu d'osciller).
    2. Arret sur le **residu stationnaire vrai** de l'itere rendu :
       ``0.5 * ||pi L - pi||_1 < tol``.
    3. Budget epuise sans convergence : l'itere est rendu seulement si son
       residu reste sous ``max_residual`` ; sinon resolution lineaire
       directe, validee par le MEME residu et refusee au-dela du MEME seuil.
    """
    k = P.shape[0]
    L = (np.eye(k) + P) / 2.0
    pi = np.full(k, 1.0 / k, dtype=float)
    resid = float("inf")
    for _ in range(int(max_iter)):
        pi_new = L.T @ pi
        s = float(pi_new.sum())
        if s > 0.0:
            pi_new = pi_new / s
        pi = pi_new
        resid = _stationary_residual(L, pi)
        if resid < tol:
            return pi
    if resid <= max_residual:
        return pi
    # Matrices quasi reductibles (Laplace 1e-9) : convergence tres lente,
    # la resolution directe tranche en petites dimensions.
    pi_direct = _direct_stationary(L)
    if _stationary_residual(L, pi_direct) <= max_residual:
        return pi_direct
    raise StationaryDistributionError(
        "RESIDU_MAX_DEPASSE",
        f"residu stationnaire {resid:.3e} apres {max_iter} iterations "
        f"(tol={tol}, max_residual={max_residual}) ; la resolution directe "
        "ne valide pas non plus -- la matrice n'est pas une chaine reguliere "
        "ou n'est pas stochastique",
    )


def stationary_distribution(
    P: np.ndarray,
    tol: float = 1e-9,
    max_iter: int = 100_000,
    max_residual: float = 1e-6,
    closed_class_policy: str = "refuse",
) -> np.ndarray:
    """Loi stationnaire ``pi`` (vecteur propre gauche pour ``lambda=1``).

    Resolution par **marche paresseuse** : on itere ``L = (I + P) / 2`` (meme
    loi stationnaire que ``P``, aperiodique) au lieu de ``P`` ; le cas
    periodique n'est plus ecarte "en pratique", il est traite. L'arret porte
    sur le **residu stationnaire vrai** ``0.5 * ||pi L - pi||_1 < tol`` de
    l'itere rendu -- pas sur la seule variation entre deux iteres. Si le
    budget ``max_iter`` est epuise, l'itere n'est rendu que sous
    ``max_residual`` ; sinon une resolution lineaire directe (petites
    dimensions) est tentee, validee par le meme residu, et le refus final
    leve ``StationaryDistributionError`` de code ``RESIDU_MAX_DEPASSE``
    (l'ancien code rendait en silence le dernier itere non converge).

    Entrees non stochastiques : l'ancienne redistribution uniforme "chaine
    absorbante" (masse nulle) a ete retiree -- ce branchement ne se
    declenchait jamais sur une matrice stochastique et masquait des entrees
    invalides ; celles-ci echouent maintenant sur le residu et sont refusees.

    Classes fermees multiples : detectees explicitement (cf.
    :func:`closed_classes`). La loi stationnaire n'etant pas unique, le
    comportement PAR DEFAUT est le refus (code
    ``CLASSES_FERMEES_MULTIPLES``) -- jamais un vecteur arbitraire rendu en
    silence. Une convention explicite peut etre demandee via
    ``closed_class_policy`` :

      - ``"refuse"`` (defaut) : refuse si plus d'une classe fermee ;
      - ``"mixture"`` : moyenne equiponderee des lois stationnaires des
        classes fermees (convention DECLAREE, pas une propriete de la
        chaine) ;
      - ``"first"`` : loi de la premiere classe fermee (plus petit indice).

    Parametres :
      - ``P`` : matrice carree dont les lignes somment a 1.
      - ``tol`` : seuil de convergence du residu stationnaire vrai.
      - ``max_iter`` : budget d'iterations de la marche paresseuse.
      - ``max_residual`` : residu maximal accepte pour rendre un resultat
        quand ``tol`` n'est pas atteint (au-dela : refus).
      - ``closed_class_policy`` : comportement en classes fermees multiples.

    Retourne un vecteur numpy de longueur ``k`` sommant a 1 (les etats
    transitoires portent une masse nulle).
    """
    P = np.asarray(P, dtype=float)
    if P.ndim != 2 or P.shape[0] == 0 or P.shape[0] != P.shape[1]:
        raise ValueError(f"P doit etre carree k x k (k>0), recu shape={P.shape}")
    if closed_class_policy not in ("refuse", "mixture", "first"):
        raise ValueError(
            "closed_class_policy doit valoir refuse|mixture|first, recu "
            f"{closed_class_policy!r}"
        )
    classes = closed_classes(P)
    if not classes:
        raise StationaryDistributionError(
            "RESIDU_MAX_DEPASSE",
            "aucune classe fermee detectee (support vide ou matrice non "
            "stochastique)",
        )
    if len(classes) > 1 and closed_class_policy == "refuse":
        sizes = [int(c.size) for c in classes]
        raise StationaryDistributionError(
            "CLASSES_FERMEES_MULTIPLES",
            f"{len(classes)} classes fermees (tailles {sizes}) : la loi "
            "stationnaire n'est pas unique ; demander une convention "
            "(closed_class_policy=mixture|first) ou mesurer par classe",
        )
    if len(classes) == 1:
        return _solve_single_closed(P, tol, max_iter, max_residual)
    selected = classes if closed_class_policy == "mixture" else classes[:1]
    k = P.shape[0]
    pi = np.zeros(k, dtype=float)
    for c in selected:
        sub = P[np.ix_(c, c)]
        law = _solve_single_closed(sub, tol, max_iter, max_residual)
        pi[c] += law
    return pi / len(selected)


# --------------------------------------------------------------------------- #
#  Renversement du temps                                                       #
# --------------------------------------------------------------------------- #


def time_reversal(P: np.ndarray, pi: np.ndarray) -> np.ndarray:
    """Chaine renversee dans le temps ``~P``.

    Definition : ``~P[i, j] = pi_j * P[j, i] / pi_i``.

    C'est la matrice de transition de la chaine vue a l'envers : ``pi``
    reste distribution stationnaire (par construction) ; mais la dynamique
    macroscopique est renversee -- les evenements rares deviennent frequents
    et vice versa. Pour une chaine satisfaisant detailed balance, ``~P = P``
    (la dynamique est symetrique sous le renversement du temps) ; sinon
    ``~P != P`` et leur divergence est precisement la fleche du temps.

    Parametres :
      - ``P`` : matrice de transition (lignes somment a 1).
      - ``pi`` : distribution stationnaire de ``P``.

    Retourne une matrice carree de meme forme ; les lignes somment a 1.
    """
    P = np.asarray(P, dtype=float)
    pi = np.asarray(pi, dtype=float)
    if P.shape[0] != P.shape[1] or P.shape[0] != pi.shape[0]:
        raise ValueError(
            f"formes incoherentes : P={P.shape}, pi={pi.shape}"
        )
    # Eviter division par zero sur les composantes nulles de pi.
    pi_safe = np.where(pi > 0, pi, 1.0)
    P_tilde = (P.T * pi_safe) / pi_safe[:, None]
    # Lignes ou pi_i = 0 : ligne uniforme (defaut conservateur ; cette etat
    # n'est jamais visite asymptotiquement de toute facon).
    zero_mask = pi == 0
    if zero_mask.any():
        k = P.shape[0]
        for i in np.where(zero_mask)[0]:
            P_tilde[i] = np.full(k, 1.0 / k)
    # Normalisation par ligne (defense en profondeur).
    row_sums = P_tilde.sum(axis=1, keepdims=True)
    return P_tilde / np.where(row_sums > 0, row_sums, 1.0)


# --------------------------------------------------------------------------- #
#  Reversibilisation : projection sur le cône reversible                       #
# --------------------------------------------------------------------------- #


def reversibilize(P: np.ndarray, pi: np.ndarray) -> np.ndarray:
    """Projection reversible de ``P`` au sens detailed-balance.

    Construction : ``P_rev[i, j] = (pi_i * P[i, j] + pi_j * P[j, i]) / (2*pi_i)``.

    C'est la construction symetrique qui force detailed balance par
    construction : la quantite ``pi_i * P_rev[i, j]`` est symmetrique en
    ``(i, j)`` donc egale a ``pi_j * P_rev[j, i]``. On perd la dynamique
    reelle au profit d'une chaine aussi proche que possible de l'originale
    tout en etant reversible -- c'est la *reversibilisation* au sens de
    Cusinato & Lecomte (cf. methode "symmetric encoding" de l'article).

    Parametres :
      - ``P`` : matrice de transition (lignes somment a 1).
      - ``pi`` : distribution stationnaire de ``P``.

    Retourne une matrice carree verifiant detailed balance par construction
    (les lignes somment a 1 ; on renormalise par precaution).
    """
    P = np.asarray(P, dtype=float)
    pi = np.asarray(pi, dtype=float)
    pi_safe = np.where(pi > 0, pi, 1.0)
    # Construction symmetrique.
    piP = pi_safe[:, None] * P              # (i, j) -> pi_i * P[i, j]
    piPt = pi_safe[None, :] * P.T           # (i, j) -> pi_j * P[j, i]
    P_rev_num = piP + piPt                  # numerateur
    # Division par 2*pi_i (normalisation par ligne naturelle).
    P_rev = P_rev_num / (2.0 * pi_safe[:, None])
    zero_mask = pi == 0
    if zero_mask.any():
        k = P.shape[0]
        for i in np.where(zero_mask)[0]:
            P_rev[i] = np.full(k, 1.0 / k)
    # Renormalisation defensive.
    row_sums = P_rev.sum(axis=1, keepdims=True)
    return P_rev / np.where(row_sums > 0, row_sums, 1.0)


# --------------------------------------------------------------------------- #
#  Detailed balance error & entropie                                           #
# --------------------------------------------------------------------------- #


def detailed_balance_error(P: np.ndarray, pi: np.ndarray) -> float:
    """Erreur L1 cumulee de detailed balance : ``sum |pi_i P[i, j] - pi_j P[j, i]|``.

    Une chaine satisfait detailed balance ssi cette erreur est nulle (a la
    tolerance numerique pres). C'est la divergence la plus directe entre
    flux aller et flux retour, agregee sur toutes les paires.

    Parametres :
      - ``P`` : matrice de transition.
      - ``pi`` : distribution stationnaire.

    Retourne un scalaire >= 0.
    """
    P = np.asarray(P, dtype=float)
    pi = np.asarray(pi, dtype=float)
    pi_safe = np.where(pi > 0, pi, 1.0)
    diff = pi_safe[:, None] * P - pi_safe[None, :] * P.T
    return float(np.sum(np.abs(diff)))


def entropy_production(P: np.ndarray, pi: np.ndarray) -> float:
    """Production d'entropie ``sigma`` au sens de Schnakenberg / Seifert.

    Definition :
    ``sigma = 1/2 sum_{i, j} (pi_i*P[i, j] - pi_j*P[j, i]) * log(pi_i*P[i, j] / pi_j*P[j, i])``.

    On moyenne sur l'element ``(i, j)`` et son symetrique ``(j, i)`` pour
    eviter le double comptage (chaque paire est comptee une fois). Toujours
    ``>= 0`` (inegalite de Jensen : ``(a-b)*log(a/b) >= 0`` pour ``a, b >= 0``).
    Egale a ``0`` ssi detailed balance est satisfaite.

    Convention numerique : on remplace les zeros de ``pi_i * P[i, j]`` par
    ``1`` (avant le log) pour eviter ``NaN`` ; les termes concernes sont
    nuls (car ``(a - 0)*log(0/b) = 0`` formellement, sans contribution).

    Parametres :
      - ``P`` : matrice de transition.
      - ``pi`` : distribution stationnaire.

    Retourne un scalaire >= 0 (en nats ; DIVISER par ``ln 2`` pour convertir
    en bits -- un nat vaut ``1 / ln 2`` bits, la conversion par
    multiplication etait une erreur de la version precedente, issue #30915).
    """
    P = np.asarray(P, dtype=float)
    pi = np.asarray(pi, dtype=float)
    pi_safe = np.where(pi > 0, pi, 1e-300)
    flux_go = pi_safe[:, None] * P          # pi_i * P[i, j]
    flux_back = pi_safe[None, :] * P.T       # pi_j * P[j, i]
    # Regularisation eps : une transition strictement irreversible (P[i, j] > 0
    # avec P[j, i] = 0) a une limite log(flux_go / 0+) -> +infini qui, sur des
    # donnees empiriques, traduit une irreversibilite totale (cycle dirige,
    # marche monotone non bornee). On borne ce terme par un petit eps (standard
    # en thermo stochastique sur matrices estimees) afin d'obtenir un scalaire
    # fini strictement positif refletant le flux net unidirectionnel.
    #
    # NB (fix ICT-19, Epic #4588) : la version precedente annulait a 0 toute
    # paire dont l'un des flux etait nul (``real_zeros``), ce qui ecrasait a
    # tort la contribution des cycles diriges (sigma = 0 pour une chaine
    # clairement irreversible). La regularisation eps restaurait sigma = 6.11
    # (vs 0.0) sur un cycle dirige 4-etats reguliarise eps=1e-3 ; sur un cycle
    # pur (P[j,i]=0 exact) elle donne un sigma grand mais fini (23.5), coherent
    # avec la limite thermodynamique. Cette correction ne change PAS les
    # matrices empiriques estimees via ``transition_matrix`` (Laplace smoothing
    # 1e-9 => tous flux strictement > 0 => ``real_zeros`` etait deja inactif),
    # donc les substrats ICT-18 (S5a marche bornee etc.) sont inchanges.
    eps = 1e-12
    fg = np.where(flux_go > 0, flux_go, eps)
    fb = np.where(flux_back > 0, flux_back, eps)
    d = (fg - fb) * np.log(fg / fb)
    sigma = 0.5 * float(np.sum(d))
    return max(sigma, 0.0)


# --------------------------------------------------------------------------- #
#  Asymetrie observable : reel vs inverse                                      #
# --------------------------------------------------------------------------- #


def trajectory_asymmetry(states: Sequence, n_symbols: int = None) -> Dict:
    """Asymetrie observable reel-vs-inverse sur la trajectoire brute.

    On inverse la trajectoire dans le temps (``states[::-1]``), on estime la
    matrice de transition dans les deux sens, puis on compare les
    distributions de paires consecutives (frequences de bigrammes ``(i, j)``
    sur la fenetre d'ordre 1). L'asymetrie est :

      - ``eta`` : demi-ecart L1 entre les **matrices de transition** estimees
        sur la trajectoire reelle et sur sa reversal -- ``0.5 * sum_ij
        |P_real[i, j] - P_back[i, j]|``, une somme sur les couples d'etats.
        Ce n'est **pas** une variation totale entre distributions de paires :
        la somme n'est **pas bornee par 1** (elle vaut 3,0 sur le cycle
        0 -> 1 -> 2 -> 0 repete, ou les six couples perces different de 1).
        Pour une grandeur bornee entre 0 et 1, voir ``pair_total_variation`` ;
      - ``entropy_real`` / ``entropy_back`` : entropies de Shannon de ces
        distributions ;
      - ``detailed_balance_error_real`` / ``detailed_balance_error_back`` :
        erreur detailed balance dans chaque sens (le systeme reel a une
        erreur ; le "systeme inverse" aussi, par construction, mais avec
        des vecteurs propres differents ; la **difference** des deux est
        l'asymetrie thermodynamique).

    Parametres :
      - ``states`` : sequence d'etats (entiers ou labels ; l'encodage est
        automatique).
      - ``n_symbols`` : taille du vocabulaire ; si ``None``, deduit de
        ``encode_states``.
    """
    encoded, mapping = encode_states(states)
    if n_symbols is None:
        n_symbols = len(mapping)
    P_real = transition_matrix(encoded, n_symbols)
    pi_real = stationary_distribution(P_real)
    db_real = detailed_balance_error(P_real, pi_real)
    sigma_real = entropy_production(P_real, pi_real)
    back_encoded = encoded[::-1]
    P_back = transition_matrix(back_encoded, n_symbols)
    pi_back = stationary_distribution(P_back)
    db_back = detailed_balance_error(P_back, pi_back)
    sigma_back = entropy_production(P_back, pi_back)
    # L1/2 entre matrices de transition : une somme sur les couples d'etats,
    # NON bornee par 1 (3,0 sur le cycle 012). La grandeur bornee est
    # `pair_total_variation`.
    eta = 0.5 * float(np.sum(np.abs(P_real - P_back)))
    return {
        "P_real": P_real,
        "P_back": P_back,
        "pi_real": pi_real,
        "pi_back": pi_back,
        "detailed_balance_error_real": db_real,
        "detailed_balance_error_back": db_back,
        "sigma_real": sigma_real,
        "sigma_back": sigma_back,
        "eta_L1half_transitions": eta,
        "n_symbols": int(n_symbols),
        "mapping": dict(mapping),
    }


def _pair_frequency_matrix(encoded: np.ndarray, n_symbols: int) -> np.ndarray:
    """Frequences empiriques des paires consecutives ``(i, j)``, somme 1.

    La matrice renvoyee est la loi empirique des transitions observees sur la
    fenetre d'ordre 1 : ``f[i, j] = n(i -> j) / n(transitions)``.
    """
    counts = np.zeros((n_symbols, n_symbols), dtype=float)
    for s, t in zip(encoded[:-1], encoded[1:]):
        counts[int(s), int(t)] += 1.0
    total = float(counts.sum())
    if total <= 0.0:
        return counts
    return counts / total


def pair_total_variation(states: Sequence, n_symbols: int | None = None) -> float:
    """Distance totale entre les distributions de paires de la trajectoire et de sa reversal.

    Cette grandeur est **bornee entre 0 et 1** : c'est la distance totale
    (variation totale) entre deux lois de probabilite, ici les lois empiriques
    des paires consecutives ``(i, j)`` de la trajectoire et de sa reversal
    (trajectoire lue a l'envers). Elle vaut 0 quand la trajectoire a les memes
    frequencies de paires que son inverse, et 1 quand les deux lois n'ont
    aucune transition en commun.

    Elle complete -- sans le remplacer -- ``eta_L1half_transitions`` (et
    ``dist_real_vs_reversed``), qui sont des demi-ecarts L1 entre matrices de
    transition et dont la somme n'est **pas** bornee par 1.

    Attention : l'instrument d'ordre 1 ne voit pas la fleche du temps d'une
    trajectoire dont l'asymetrie est portee par les **blocs** (ordre > 1).
    Sur le mot periodique ``001011`` lu sur le cycle, la presente grandeur
    vaut 0, comme ``sigma`` et ``eta`` : c'est une limite de l'instrument, pas
    une absence de structure. Les blocs de longueur 4 lus a l'endroit et a
    l'envers different de 2/3, ceux de longueur 5 de 1 : c'est ce que mesure
    ``block_total_variation``.

    Parametres :
      - ``states`` : sequence d'etats (entiers ou labels ; l'encodage est
        automatique).
      - ``n_symbols`` : taille du vocabulaire ; si ``None``, deduit de
        ``encode_states``.
    """
    encoded, mapping = encode_states(states)
    if n_symbols is None:
        n_symbols = len(mapping)
    f_real = _pair_frequency_matrix(encoded, n_symbols)
    f_back = _pair_frequency_matrix(encoded[::-1], n_symbols)
    return 0.5 * float(np.sum(np.abs(f_real - f_back)))


def _block_law(
    encoded: np.ndarray, block_length: int, cyclic: bool
) -> Dict[Tuple[int, ...], float]:
    """Loi empirique des blocs consecutifs de longueur donnee, somme 1.

    Chaque bloc est un tuple de ``block_length`` etats consecutifs. En lecture
    lineaire, les blocs commencent aux positions ``0 .. n - block_length`` ; en
    lecture cyclique (``cyclic=True``), a toutes les positions, le dernier etat
    etant suivi du premier.
    """
    n = len(encoded)
    counts: Dict[Tuple[int, ...], float] = {}
    starts = range(n) if cyclic else range(n - block_length + 1)
    for t in starts:
        block = tuple(int(encoded[(t + k) % n]) for k in range(block_length))
        counts[block] = counts.get(block, 0.0) + 1.0
    total = sum(counts.values())
    if total <= 0.0:
        return counts
    return {block: count / total for block, count in counts.items()}


def block_total_variation(
    states: Sequence, block_length: int, cyclic: bool = False
) -> float:
    """Distance totale entre les blocs de longueur L lus a l'endroit et a l'envers.

    Generalise ``pair_total_variation`` (retrouvee pour ``block_length = 2`` en
    lecture lineaire) aux blocs de ``block_length`` etats consecutifs. La
    trajectoire est lue par fenetres glissantes de cette longueur ; la loi
    empirique des blocs lus a l'endroit est comparee a celle des blocs de la
    trajectoire inversee, c'est-a-dire des memes blocs lus a l'envers. La
    distance totale entre ces deux lois est **bornee entre 0 et 1** : 0 si
    chaque bloc a la meme frequence que son image miroir, 1 si aucun bloc n'est
    partage.

    C'est l'instrument qui voit une fleche du temps portee par les blocs, la
    ou l'ordre 1 (``sigma``, ``eta``, ``pair_total_variation``) ne voit rien.
    Sur le mot periodique ``001011`` lu sur le cycle, les trois grandeurs
    d'ordre 1 valent 0, alors que la presente distance vaut 2/3 pour les blocs
    de longueur 4 et 1 pour ceux de longueur 5.

    Sur un echantillon fini, la distance croit avec la longueur des blocs meme
    sans fleche du temps : les blocs deviennent rares, puis uniques. Elle ne se
    lit donc sur une trajectoire reelle qu'avec un temoin de meme taille.

    Parametres :
      - ``states`` : sequence d'etats (entiers ou labels ; l'encodage est
        automatique).
      - ``block_length`` : longueur L des blocs, entier >= 1.
      - ``cyclic`` : si vrai, la trajectoire est lue comme un cycle (le dernier
        etat est suivi du premier) ; sinon lecture lineaire.

    Leve ``ValueError`` si ``block_length`` n'est pas un entier >= 1, ou si la
    trajectoire compte moins de ``block_length`` etats.
    """
    if int(block_length) != block_length or block_length < 1:
        raise ValueError(
            f"block_length doit etre un entier >= 1, recu {block_length!r}"
        )
    block_length = int(block_length)
    encoded, _ = encode_states(states)
    if len(encoded) < block_length:
        raise ValueError(
            "trajectoire trop courte : "
            f"{len(encoded)} etats pour des blocs de longueur {block_length}"
        )
    law_forward = _block_law(encoded, block_length, cyclic)
    law_backward = _block_law(encoded[::-1], block_length, cyclic)
    return 0.5 * sum(
        abs(law_forward.get(block, 0.0) - law_backward.get(block, 0.0))
        for block in set(law_forward) | set(law_backward)
    )


# --------------------------------------------------------------------------- #
#  Comparaison orchestrateur : 3 trajectoires (reel / inverse / reversible)   #
# --------------------------------------------------------------------------- #


def compare_real_reversed_reversibilized(
    states: Sequence, n_symbols: int = None
) -> Dict:
    """Orchestrateur : evalue les 3 regimes et mesure ce qu'on perd a la reversibilisation.

    Trois matrices de transition sont comparees :

      - ``P_real`` : chaine estimee sur la trajectoire reelle ;
      - ``P_reversed`` : chaine de la trajectoire inversee dans le temps ;
      - ``P_reversibilized`` : projection reversible de ``P_real`` (perte la
        composante irreversible).

    Les quantites mesurees :

      - ``sigma_real`` / ``sigma_reversibilized`` : production d'entropie.
        La reversibilisee doit avoir ``sigma ~ 0`` par construction ;
        l'ecart a 0 mesure la precision numerique de la construction.
      - ``db_error_real`` / ``db_error_reversibilized`` : detailed balance.
      - ``dist_real_vs_reversibilized`` : L1/2 entre la chaine reelle et sa
        projection reversible. C'est **la perte a la reversibilisation** :
        plus elle est grande, plus la trajectoire portait de structure
        irreversible (une signature thermodynamique de l'agentivite
        emergente).
      - ``dist_real_vs_reversed`` : L1/2 entre la chaine reelle et son
        inverse ; mesure si le renversement du temps change qualitativement
        la dynamique. Comme ``eta``, cette somme porte sur les couples
        d'etats et n'est **pas bornee par 1** (3,0 sur le cycle 012) ; la
        grandeur bornee entre 0 et 1 est ``pair_total_variation``.
      - ``dist_reversed_vs_reversibilized`` : L1/2 entre l'inverse et la
        reversible ; pour une chaine reelle reversible, ces deux sont
        identiques a la chaine reelle, donc cette distance tend vers 0 ;
        pour une chaine irreversible, l'inverse est "egalement irreversible
        dans l'autre sens" et la reversible est le compromis symetrique.

    Parametres :
      - ``states`` : sequence d'etats (entiers ou labels).
      - ``n_symbols`` : taille du vocabulaire ; si ``None``, deduit de
        ``encode_states``.
    """
    encoded, mapping = encode_states(states)
    if n_symbols is None:
        n_symbols = len(mapping)
    back = encoded[::-1]
    P_real = transition_matrix(encoded, n_symbols)
    P_back = transition_matrix(back, n_symbols)
    pi_real = stationary_distribution(P_real)
    pi_back = stationary_distribution(P_back)
    P_reversed = time_reversal(P_real, pi_real)
    P_reversibilized = reversibilize(P_real, pi_real)
    pi_rev = stationary_distribution(P_reversibilized)
    return {
        "P_real": P_real,
        "P_reversed": P_reversed,
        "P_reversibilized": P_reversibilized,
        "pi_real": pi_real,
        "pi_reversed": stationary_distribution(P_reversed),
        "pi_reversibilized": pi_rev,
        "sigma_real": entropy_production(P_real, pi_real),
        "sigma_reversed": entropy_production(P_reversed, pi_back),
        "sigma_reversibilized": entropy_production(P_reversibilized, pi_rev),
        "db_error_real": detailed_balance_error(P_real, pi_real),
        "db_error_reversed": detailed_balance_error(P_reversed, pi_back),
        "db_error_reversibilized": detailed_balance_error(P_reversibilized, pi_rev),
        "dist_real_vs_reversed": 0.5 * float(np.sum(np.abs(P_real - P_reversed))),
        "dist_real_vs_reversibilized": 0.5 * float(
            np.sum(np.abs(P_real - P_reversibilized))
        ),
        "dist_reversed_vs_reversibilized": 0.5 * float(
            np.sum(np.abs(P_reversed - P_reversibilized))
        ),
        "n_symbols": int(n_symbols),
        "mapping": dict(mapping),
    }
