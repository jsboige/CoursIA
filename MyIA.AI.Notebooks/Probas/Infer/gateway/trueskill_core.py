# -*- coding: utf-8 -*-
"""Coeur du service TrueSkill (Probas/Infer.NET), pli 0 v2 de l'Epic #19571.

Logique reprise du jumeau ``Infer-07b-TrueSkill-Formules-Fermees-CSharp.ipynb``
(formes fermees EP de Herbrich-Minka-Graepel, NIPS 19 / 2006), adaptee au
contrat REST JSON du service notebook-http (issue #27217).

L'organe natif du calcul est la forme fermee EP : elle est implementee ici en
Python pur (module ``math`` seul), SANS reimplementation du moteur Infer.NET. La
bibliotheque publique ``trueskill`` (Heungsub Lee, reference communautaire)
n'est utilisee QUE par les tests, comme verification independante du cœur —
jamais appelee par ce module (regle organ-first : l'organe calcule, la
reference verifie).

Contrat REST (carnet phare ``Infer-07b-...-Python.ipynb``, cellule annotee) :
    POST /probas/trueskill
      {"games": [{"teams": [["A","B"],["C"]], "ranks": [1,2]}, ...],
       "initial": {"mu": 25.0, "sigma": 8.333}?,
       "beta": <float>?}
    -> {"status": "ok",     "data": {"players": {"A": {"mu":..,"sigma":..}, ...}}}
    -> {"status": "invalid","error": "<motif>"}   (entree incoherente)
    -> {"status": "error",  "error": "<motif>"}   (defaut interne)

Modele : apprentissage EN LIGNE (une passe sequentielle par partie, jamais
itere) — c'est la production TrueSkill. Pour chaque partie, les equipes sont
traitees par paires de rangs consecutifs ; une equipe est reduite a la SOMME
des competences de ses joueurs (mu = somme des mu, variance = somme des
variances + beta^2 par joueur pour le bruit de performance). La mise a jour
closed-form (V, W) est ensuite repartie a chaque joueur au prorata de sa
variance, exactement comme dans le jumeau C# (cellules 3, 6, 9).
"""
from __future__ import annotations

import math
from typing import Dict, List, Optional, Sequence, Tuple

# Parametres TrueSkill par defaut (identiques a Infer-07 / Infer-07b).
DEFAULT_MU = 25.0
DEFAULT_SIGMA = 25.0 / 3.0
# beta = ecart-type du bruit de performance ; sa variance vaut beta^2.
DEFAULT_BETA = (25.0 / 3.0) / 2.0


# --------------------------------------------------------------------------
# Formes fermees EP (Herbrich-Minka-Graepel, NIPS 19 / 2006)
# --------------------------------------------------------------------------

def _phi(t: float) -> float:
    """Densite de la Gaussienne centree reduite."""
    return math.exp(-0.5 * t * t) / math.sqrt(2.0 * math.pi)


def _Phi(t: float) -> float:
    """Fonction de repartition de la Gaussienne centree reduite."""
    return 0.5 * (1.0 + math.erf(t / math.sqrt(2.0)))


_RACINE_2 = math.sqrt(2.0)
_RACINE_PI_SUR_2 = math.sqrt(math.pi / 2.0)


def _erfcx(t: float) -> float:
    """``exp(t^2) * erfc(t)`` pour ``t >= 0``, sans debordement ni sous-flottement.

    ``erfc(t)`` tombe a zero a partir de ``t ~ 27,3`` alors que ce produit
    reste d'ordre ``1 / (t * sqrt(pi))`` : c'est la queue de la Gaussienne
    rapportee a sa densite. En dessous de 26, le produit se calcule tel quel ;
    au-dela, il prend son developpement asymptotique

        erfcx(t) = (1 / (t * sqrt(pi))) * (1 - 1/(2 t^2) + 3/(2 t^2)^2 - ...),

    dont les termes decroissent assez vite des 26 pour que sept suffisent
    (le huitieme peserait moins de 2e-17).
    """
    if t < 26.0:
        return math.exp(t * t) * math.erfc(t)
    terme = 1.0 / (t * math.sqrt(math.pi))
    somme = terme
    raison = -1.0 / (2.0 * t * t)
    for k in range(1, 7):
        terme *= (2.0 * k - 1.0) * raison
        somme += terme
    return somme


def _integrale_bande(a: float, w: float, e: float) -> float:
    """Integrale de ``0`` a ``w`` de ``exp(a*u - u^2/2)``, pour ``a <= 0`` et ``w > 0``.

    ``e = a*w - w^2/2`` (``<= 0``) est le logarithme du rapport de l'integrand
    entre ses deux bords. La forme est choisie d'apres ce rapport :

    - bande etroite (``e > -1``) : la somme ``w * S``, avec

          S = somme(n >= 0) He_n(a) * w^n / (n+1)!,

      ou ``He_n`` est le polynome de Hermite probabiliste ; c'est le
      developpement en serie de la primitive, dont les termes restent de
      l'ordre du resultat ;
    - sinon : la forme fermee

          sqrt(pi/2) * (erfcx(-a/sqrt(2)) - erfcx(-(a - w)/sqrt(2)) * exp(e)),

      ou la difference ne porte que sur des quantites de meme ordre.
    """
    if e > -1.0:
        p = a * w
        q = 0.5 * w * w
        anterieur, courant = 1.0, p
        factorielle = 1.0
        somme = 1.0
        petits = 0
        for n in range(1, 60):
            factorielle *= n + 1
            terme = courant / factorielle
            somme += terme
            petits = petits + 1 if abs(terme) < 1e-19 else 0
            if petits == 3:
                break
            anterieur, courant = courant, p * courant - 2.0 * q * n * anterieur
        return w * somme
    return _RACINE_PI_SUR_2 * (
        _erfcx(-a / _RACINE_2) - _erfcx(-(a - w) / _RACINE_2) * math.exp(e)
    )


def _moments_bande(a: float, b: float) -> Tuple[float, float]:
    """``(V, W)`` de la Gaussienne centree reduite tronquee a la bande [b, a].

    Pour ``Z`` de loi N(0, 1) conditionnee a ``b <= Z <= a`` : ``V = E[Z]`` et
    ``W = 1 - Var(Z)``. Par integration par parties, avec ``D = Phi(a) - Phi(b)``,

        V = (phi(b) - phi(a)) / D,
        W = V^2 + (a*phi(a) - b*phi(b)) / D.

    Evaluees telles quelles, ces expressions divisent par zero des que ``D``
    n'est plus representable (marge nulle, bande lointaine) et perdent leurs
    chiffres bien avant, parce que ``D`` est une difference de nombres plus
    grands que lui. Trois cas, sans aucune difference de ce genre :

    - ``a == b`` : la bande se reduit a un point, la loi tronquee est
      degeneree : ``V = a`` et ``W = 1`` ;
    - bande a cheval sur zero (``b < 0 < a``) : ``D`` est la difference de
      deux termes de signes opposes,
      ``0.5 * (erf(a/sqrt(2)) - erf(b/sqrt(2)))`` ; les numerateurs gardent
      leur forme directe ;
    - bande a gauche de zero (``b < a <= 0``) : tout est rapporte a la densite
      du bord le plus proche de zero. Avec ``w = a - b``,
      ``e = a*w - w^2/2``, ``I1 = 1 - exp(e)`` et ``I0`` l'integrale rendue
      par ``_integrale_bande(a, w, e)`` (``D = phi(a) * I0``),

          V = -I1 / I0,        W = V^2 + (w + b*I1) / I0.
    """
    if a == b:
        return a, 1.0
    if b < 0.0 < a:
        denom = 0.5 * (math.erf(a / _RACINE_2) - math.erf(b / _RACINE_2))
        phi_a, phi_b = _phi(a), _phi(b)
        v = (phi_b - phi_a) / denom
        return v, v * v + (a * phi_a - b * phi_b) / denom
    w = a - b
    e = a * w - 0.5 * w * w
    i1 = -math.expm1(e)
    i0 = _integrale_bande(a, w, e)
    v = -i1 / i0
    return v, v * v + (w + b * i1) / i0


def V(t: float) -> float:
    """V(t) = phi(t) / Phi(t), fonction de troncature de Herbrich 2006."""
    if t < 0.0:
        # Phi(t) = phi(t) * sqrt(pi/2) * erfcx(-t/sqrt(2)).
        return 1.0 / (_RACINE_PI_SUR_2 * _erfcx(-t / _RACINE_2))
    return _phi(t) / _Phi(t)


def W(t: float) -> float:
    """W(t) = V(t) * (V(t) + t)."""
    v = V(t)
    return v * (v + t)


def match_update(
    winner: Tuple[float, float],
    loser: Tuple[float, float],
    beta2: float,
) -> Tuple[Tuple[float, float], Tuple[float, float]]:
    """Mise a jour EP closed-form d'un match (w bat l).

    Moment matching EXACT du marginal incline (identite du probit), comme
    ``WinnerUpdate`` du jumeau C# (cellule 9). Les entrees/sorties sont des
    couples ``(mu, variance)`` ; ``beta2`` est la variance de performance
    additionnelle portee par le facteur de comparaison (2*beta^2 pour un match
    1v1 ; pour une equipe, la somme des beta^2 des joueurs est deja dans la
    variance d'equipe, on ne rajoute donc ici que le bruit propre a la paire).

    Returns:
        ``(winner_apres, loser_apres)``, chacun ``(mu, variance)``.
    """
    mw, vw = winner
    ml, vl = loser
    c = math.sqrt(vw + vl + beta2)
    t = (mw - ml) / c
    vt, wt = V(t), W(t)
    # En queue negative extreme, la soustraction dans W peut perdre ses chiffres
    # significatifs : refuser une mise a jour plutot que rendre une variance invalide.
    if (not math.isfinite(vt) or not math.isfinite(wt) or wt < 0.0
            or wt > 1.0 or (t < 0.0 and wt == 0.0)):
        raise ArithmeticError("facteur de troncature numeriquement invalide")
    mu_w = mw + vw / c * vt
    var_w = vw * (1.0 - vw / (c * c) * wt)
    mu_l = ml - vl / c * vt
    var_l = vl * (1.0 - vl / (c * c) * wt)
    return (mu_w, var_w), (mu_l, var_l)


# --------------------------------------------------------------------------
# Application d'une partie (equipes ordonnees par rang)
# --------------------------------------------------------------------------

def _ppf(p: float) -> float:
    """Quantile de la Gaussienne centree reduite (inverse de _Phi).

    Approximation rationnelle d'Acklam, suffisamment precise pour la marge de
    nul (portee de la reference trueskill.calc_draw_margin).
    """
    # Coefficients d'Acklam.
    a = [-3.969683028665376e+01, 2.209460984245205e+02, -2.759285104469687e+02,
         1.383577518672690e+02, -3.066479806614716e+01, 2.506628277459239e+00]
    b = [-5.447609879822406e+01, 1.615858368580409e+02, -1.556989798598866e+02,
         6.680131188771972e+01, -1.328068155288572e+01]
    c = [-7.784894002430293e-03, -3.223964580411365e-01, -2.400758277161838e+00,
         -2.549732539343734e+00, 4.374664141464968e+00, 2.938163982698783e+00]
    d = [7.784695709041462e-03, 3.224671290700398e-01, 2.445134137142996e+00,
         3.754408661907416e+00]
    plow, phigh = 0.02425, 1 - 0.02425
    if p < plow:
        q = math.sqrt(-2 * math.log(p))
        return (((((c[0]*q+c[1])*q+c[2])*q+c[3])*q+c[4])*q+c[5]) / \
               ((((d[0]*q+d[1])*q+d[2])*q+d[3])*q+1)
    if p > phigh:
        q = math.sqrt(-2 * math.log(1 - p))
        return -(((((c[0]*q+c[1])*q+c[2])*q+c[3])*q+c[4])*q+c[5]) / \
                ((((d[0]*q+d[1])*q+d[2])*q+d[3])*q+1)
    q = p - 0.5
    r = q * q
    return (((((a[0]*r+a[1])*r+a[2])*r+a[3])*r+a[4])*r+a[5])*q / \
           (((((b[0]*r+b[1])*r+b[2])*r+b[3])*r+b[4])*r+1)


def draw_margin(draw_probability: float, size: int, beta: float) -> float:
    """Marge de nul : quantile de la proba de nul, calibre sur beta*sqrt(size).

    Portee de trueskill.calc_draw_margin.
    """
    return _ppf((draw_probability + 1) / 2.0) * math.sqrt(size) * beta


def _moments_nul(diff: float, margin: float) -> Tuple[float, float]:
    """``(V, W)`` du facteur de nul, pour une marge normalisee ``margin``.

    La troncature bilaterale porte sur ``|d| < margin`` : bande de travail
    ``[b, a] = [-margin - |diff|, margin - |diff|``, retournee par symetrie
    quand ``diff < 0``.
    """
    abs_diff = abs(diff)
    v, w = _moments_bande(margin - abs_diff, -margin - abs_diff)
    return v * (-1.0 if diff < 0 else 1.0), w


def V_draw(diff: float, margin: float) -> float:
    """V du match nul, troncature bilaterale sur ``|d| < margin``.

    Marge nulle : la bande se reduit au point ``d = 0`` et ``V`` vaut sa
    limite, ``-diff``.
    """
    return _moments_nul(diff, margin)[0]


def W_draw(diff: float, margin: float) -> float:
    """W du match nul, troncature bilaterale sur ``|d| < margin``.

    ``W = 1 - Var`` de la loi tronquee, en unite de variance prior : c'est le
    facteur commun de reduction de la variance. Il tend vers ``1`` chaque fois
    que la loi tronquee devient de variance quasi nulle :

    - marge nulle (``draw_probability`` nul, valeur par defaut du contrat) : la
      bande se reduit au point ``d = 0`` ; l'egalite exacte des performances
      est observee ;
    - bande tres eloignee de la moyenne (``A = |d| - margin`` grand) : la loi
      tronquee se concentre au bord de la bande, avec une variance en
      ``1/A^2``.
    """
    return _moments_nul(diff, margin)[1]


def match_update_draw(
    a: Tuple[float, float],
    b: Tuple[float, float],
    beta2: float,
    margin: float,
) -> Tuple[Tuple[float, float], Tuple[float, float]]:
    """Mise a jour EP d'un match NUL : rapproche les deux joueurs.

    La troncature agit sur la bande |d| < margin ; le joueur le moins bon
    monte, le meilleur descend, et les deux variances baissent (production
    TrueSkill). ``margin`` est la marge de nul (draw_margin). Formules portees
    de trueskill.v_draw/w_draw appliquees a la difference normalisee.
    """
    ma, va = a
    mb, vb = b
    c = math.sqrt(va + vb + beta2)
    diff = (ma - mb) / c
    marge_norm = margin / c
    vd, wd = V_draw(diff, marge_norm), W_draw(diff, marge_norm)
    mu_a = ma + va / c * vd
    var_a = va * (1.0 - va / (c * c) * wd)
    mu_b = mb - vb / c * vd
    var_b = vb * (1.0 - vb / (c * c) * wd)
    return (mu_a, var_a), (mu_b, var_b)


class _Rating:
    """Etat (mu, variance) mutable d'un joueur pendant le deroule."""

    __slots__ = ("mu", "var")

    def __init__(self, mu: float, sigma: float) -> None:
        self.mu = mu
        self.var = sigma * sigma


def _propagate_pair(
    ratings: Dict[str, _Rating],
    equipe_w: Sequence[str],
    equipe_l: Sequence[str],
    beta2: float,
    nul: bool,
    margin: float = 0.0,
) -> None:
    """Propagation EP exacte d'une paire d'equipes.

    Formules portees du jumeau C# et de la reference ``trueskill`` :
      - equipe = somme des skills ; variance d'equipe = somme des variances,
        bruit de performance = beta^2 par joueur ;
      - la troncature agit sur la difference d'equipes (match_update, ou
        match_update_draw pour un nul avec ``margin`` = marge de nul) ;
      - la mise a jour est repartie a chaque joueur au prorata de sa variance
        de PERFORMANCE (var_j + beta^2), propagation cavity du SumFactor.
    """
    mu_w = sum(ratings[p].mu for p in equipe_w)
    mu_l = sum(ratings[p].mu for p in equipe_l)
    var_w = sum(ratings[p].var for p in equipe_w)
    var_l = sum(ratings[p].var for p in equipe_l)
    perf = beta2 * (len(equipe_w) + len(equipe_l))

    if nul:
        (nw_mu, nw_var), (nl_mu, nl_var) = match_update_draw(
            (mu_w, var_w), (mu_l, var_l), perf, margin
        )
    else:
        (nw_mu, nw_var), (nl_mu, nl_var) = match_update(
            (mu_w, var_w), (mu_l, var_l), perf
        )

    dmu_w, dvar_w = nw_mu - mu_w, nw_var - var_w
    dmu_l, dvar_l = nl_mu - mu_l, nl_var - var_l

    # Repartition de la mise a jour d'equipe a chaque joueur, au prorata de sa
    # variance de skill (forme fermee online du jumeau C#, WinnerUpdate /
    # production TrueSkill) :
    #   mu_j   += (var_j / var_equipe) * dmu_equipe
    #   var_j  += (var_j / var_equipe) * dvar_equipe
    # Exact en 1v1 (mu 29.21/20.79, sigma 7.1948 = posterior Infer-07) ; en
    # equipe, concorde en mu avec la reference EP iteree (27.97), la variance
    # individuelle etant plus reduite en une passe qu'a convergence (divergence
    # online vs EP iteree, documentee dans le carnet).
    def _equipe(equipe, var_e, dmu, dvar):
        for p in equipe:
            r = ratings[p]
            part = r.var / var_e if var_e > 0 else 1.0 / len(equipe)
            r.mu += part * dmu
            r.var = max(1e-9, r.var + part * dvar)

    _equipe(equipe_w, var_w, dmu_w, dvar_w)
    _equipe(equipe_l, var_l, dmu_l, dvar_l)


def _apply_game(
    ratings: Dict[str, _Rating],
    teams: Sequence[Sequence[str]],
    ranks: Sequence[int],
    beta: float,
    draw_probability: float = 0.0,
) -> None:
    """Applique une partie : paires de rangs consecutifs, propagation cavity.

    Deux equipes de meme rang font match nul : la paire est traitee par le
    facteur de nul (rapprochement des competences), avec la marge de nul
    deduite de ``draw_probability`` et du nombre de joueurs de la paire. Une
    probabilite de nul nulle laisse la marge nulle : le nul est alors
    l'observation exacte de l'egalite des performances.
    """
    beta2 = beta * beta
    for i in range(len(teams) - 1):
        j = i + 1
        nul = ranks[i] == ranks[j]
        marge = 0.0
        if nul and draw_probability > 0.0:
            taille = len(teams[i]) + len(teams[j])
            marge = draw_margin(draw_probability, taille, beta)
        _propagate_pair(ratings, list(teams[i]), list(teams[j]), beta2, nul, marge)


# --------------------------------------------------------------------------
# Contrat REST
# --------------------------------------------------------------------------

def _validate_initial(initial: object) -> Optional[Tuple[float, float]]:
    """Valide le bloc ``initial`` optionnel. None si absent ou invalide.

    Renvoie ``(mu, sigma)`` si fourni et valide, ``(DEFAULT_MU, DEFAULT_SIGMA)``
    si absent, ou ``None`` si present mais incoherent (mu non reel, sigma<=0).
    Le sentinel ``"absent"`` distingue l'absence d'une erreur : on renvoie un
    tuple a 3 elements ``(mu, sigma, ok)``.
    """
    if initial is None:
        return (DEFAULT_MU, DEFAULT_SIGMA, True)  # type: ignore[return-value]
    if not isinstance(initial, dict):
        return None
    mu = initial.get("mu", DEFAULT_MU)
    sigma = initial.get("sigma", DEFAULT_SIGMA)
    try:
        mu_f = float(mu)
        sigma_f = float(sigma)
    except (TypeError, ValueError):
        return None
    if not (math.isfinite(mu_f) and math.isfinite(sigma_f)) or sigma_f <= 0:
        return None
    return (mu_f, sigma_f, True)  # type: ignore[return-value]


def solve_request(payload: object) -> dict:
    """Contrat REST : valide le corps JSON, deroule les parties, rend players.

    ``payload`` est le corps deja parse en dict (la cellule d'endpoint gere les
    differentes formes de REQUEST). Aucune exception ne fuit : tout chemin
    d'erreur retourne un statut ``invalid`` ou ``error`` avec son motif.
    """
    if not isinstance(payload, dict):
        return {"status": "invalid", "error": "corps JSON attendu (objet)"}

    games = payload.get("games")
    if not isinstance(games, list) or not games:
        return {"status": "invalid", "error": "champ 'games' : liste non vide requise"}

    init = _validate_initial(payload.get("initial"))
    if init is None:
        return {"status": "invalid", "error": "bloc 'initial' incoherent (mu reel, sigma>0)"}
    mu0, sigma0, _ = init  # type: ignore[misc]

    beta = payload.get("beta", DEFAULT_BETA)
    try:
        beta_f = float(beta)
    except (TypeError, ValueError):
        return {"status": "invalid", "error": "'beta' doit etre un reel"}
    if not math.isfinite(beta_f) or beta_f <= 0:
        return {"status": "invalid", "error": "'beta' doit etre un reel > 0"}

    dp = payload.get("draw_probability", 0.0)
    try:
        dp_f = float(dp)
    except (TypeError, ValueError):
        return {"status": "invalid", "error": "'draw_probability' doit etre un reel"}
    if not math.isfinite(dp_f) or not (0.0 <= dp_f < 1.0):
        return {"status": "invalid", "error": "'draw_probability' dans [0, 1["}

    ratings: Dict[str, _Rating] = {}

    def _rating_of(name: str) -> _Rating:
        if name not in ratings:
            ratings[name] = _Rating(mu0, sigma0)
        return ratings[name]

    try:
        for gi, game in enumerate(games):
            if not isinstance(game, dict):
                return {"status": "invalid", "error": f"partie {gi} : objet attendu"}
            teams = game.get("teams")
            ranks = game.get("ranks")
            if not isinstance(teams, list) or len(teams) < 2:
                return {"status": "invalid", "error": f"partie {gi} : 'teams' >= 2 equipes"}
            if not isinstance(ranks, list) or len(ranks) != len(teams):
                return {"status": "invalid", "error": f"partie {gi} : 'ranks' aligne sur 'teams'"}
            norm_teams: List[List[str]] = []
            norm_ranks: List[int] = []
            for ti, team in enumerate(teams):
                if not isinstance(team, list) or not team:
                    return {"status": "invalid", "error": f"partie {gi} equipe {ti} : liste non vide"}
                joueurs: List[str] = []
                for p in team:
                    if not isinstance(p, str) or not p:
                        return {"status": "invalid", "error": f"partie {gi} equipe {ti} : noms non vides"}
                    joueurs.append(p)
                    _rating_of(p)
                norm_teams.append(joueurs)
                rk = ranks[ti]
                if not isinstance(rk, int) or rk < 1:
                    return {"status": "invalid", "error": f"partie {gi} equipe {ti} : rang entier >= 1"}
                norm_ranks.append(rk)
            # Ordonner les equipes par rang croissant (meilleur d'abord).
            ordre = sorted(range(len(norm_teams)), key=lambda k: norm_ranks[k])
            teams_triees = [norm_teams[k] for k in ordre]
            ranks_tries = [norm_ranks[k] for k in ordre]
            _apply_game(ratings, teams_triees, ranks_tries, beta_f, dp_f)
    except Exception as exc:  # pragma: no cover - garde-fou contractuel
        return {"status": "error", "error": f"{type(exc).__name__}: {exc}"}

    players = {
        name: {"mu": round(r.mu, 4), "sigma": round(math.sqrt(r.var), 4)}
        for name, r in ratings.items()
    }
    return {"status": "ok", "data": {"players": players}}
