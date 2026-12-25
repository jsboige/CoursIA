"""Prévision de variance HAR sur les rendements au carré (#34558).

Module pur (numpy seul) partagé par ``main.py`` et ``research.ipynb``, testé par
``tests/test_har_rv_variance.py``. Les variances sont **journalières** ;
l'annualisation est une fonction à part.

Deux calculs cohabitent :

- ``legacy`` : le calcul d'origine, conservé pour rejouer les mesures passées.
  Il prend l'exponentielle de la moyenne des logarithmes prévus (une moyenne
  géométrique, biaisée vers le bas) sur ``horizon - 1`` pas, puis annualise par
  ``252 / horizon`` alors que la valeur est déjà journalière.
- ``corrected`` : moyenne arithmétique, sur ``horizon`` pas, des variances
  ``exp(prévision) * smear``, où ``smear`` est la moyenne des exponentielles
  des résidus de la régression (correction du biais de retransformation
  logarithmique, dite « smearing ») ; annualisation par 252.
"""

import numpy as np

VARIANCE_MODES = ("corrected", "legacy")
TRADING_DAYS = 252
RV_FLOOR = 1e-12  # plancher d'origine avant le logarithme, commun aux deux modes
NAIVE_WINDOW = 22


def check_variance_mode(mode):
    if mode not in VARIANCE_MODES:
        raise ValueError(f"unknown variance mode {mode!r}, expected {VARIANCE_MODES}")


def log_variance(rv):
    """Logarithme des variances journalières, bornées par ``RV_FLOOR``."""
    return np.log(np.maximum(np.asarray(rv, dtype=float), RV_FLOOR))


def fit_har(rv):
    """Ajuste HAR(1, 5, 22) par moindres carrés sur la fenêtre ``rv``.

    Renvoie ``(coefs, smear)`` ou ``None`` si la fenêtre est trop courte.
    """
    log_rv = log_variance(rv)
    n = len(log_rv)
    if n < 53:
        return None

    X = []
    y = []
    for i in range(22, n - 1):
        X.append([1.0, log_rv[i],
                  float(np.mean(log_rv[i - 4:i + 1])),
                  float(np.mean(log_rv[i - 21:i + 1]))])
        y.append(log_rv[i + 1])
    X = np.array(X)
    y = np.array(y)

    coefs = np.linalg.lstsq(X, y, rcond=None)[0]
    smear = float(np.mean(np.exp(y - X @ coefs)))
    return tuple(float(c) for c in coefs), smear


def forecast_log_path(rv, coefs, steps):
    """Prévisions itérées des ``steps`` prochains logarithmes de variance."""
    hist = list(log_variance(rv)[-22:])
    b0, bd, bw, bm = coefs
    path = []
    for _ in range(steps):
        tail = hist[-22:]
        pred = (b0 + bd * tail[-1] + bw * float(np.mean(tail[-5:]))
                + bm * float(np.mean(tail)))
        hist.append(pred)
        path.append(pred)
    return np.array(path)


def daily_variance(rv, fit, horizon, mode):
    """Variance journalière moyenne prévue sur ``horizon`` jours."""
    check_variance_mode(mode)
    coefs, smear = fit
    if mode == "legacy":
        path = forecast_log_path(rv, coefs, horizon - 1)
        return float(np.exp(np.mean(path)))
    path = forecast_log_path(rv, coefs, horizon)
    return float(smear * np.mean(np.exp(path)))


def naive_daily_variance(rv, mode, window=NAIVE_WINDOW):
    """Référence sans modèle : moyenne des ``window`` dernières variances.

    En ``legacy``, moyenne géométrique (le ``naivevol`` mesuré par #26329) ;
    en ``corrected``, moyenne arithmétique.
    """
    check_variance_mode(mode)
    recent = np.asarray(rv, dtype=float)[-window:]
    if mode == "legacy":
        return float(np.exp(np.mean(log_variance(recent))))
    return float(np.mean(recent))


def annualized_variance(daily_var, horizon, mode):
    """Variance annuelle telle que la stratégie l'utilise."""
    check_variance_mode(mode)
    if mode == "legacy":
        return daily_var * TRADING_DAYS / horizon
    return daily_var * TRADING_DAYS


def target_weight(var_ann, target_vol, n_lines):
    """Poids d'une ligne en ciblage de volatilité, avant plafond.

    Chaque ligne reçoit ``1 / n_lines`` du capital, multiplié par
    ``target_vol / vol prévue``. Aucun rendement moyen n'est estimé.
    """
    return target_vol / float(np.sqrt(var_ann)) / n_lines
