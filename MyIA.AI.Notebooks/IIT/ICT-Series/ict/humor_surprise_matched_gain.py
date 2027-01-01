"""Terrain 1 (#35130) : à surprise appariée, le gain factuel rejoint-il mieux
la préférence des lecteurs-modèles quand le modèle est grand ?

Les paires sont appariées par la surprise (instrument A) et classées par le
gain factuel ``G`` (instrument B), calculé pour chaque taille de modèle.
L'observation indépendante est la préférence majoritaire de lecteurs-modèles
en aveugle, chaque paire étant lue dans les deux ordres.

Ce module porte ce qui se fixe avant toute lecture : l'analyse pré-enregistrée
(:func:`analyser`), sans modèle -- elle ne manipule que des classements et des
choix déjà produits. Fiche :
``docs/ict/ict35i-surprise-egale-gain-factuel-humour-pre-enregistrement.md``.

Deux règles y sont lues côte à côte.

- **Règle primaire** (le résultat publié) : le grand modèle atteint le seuil
  d'accords, dépasse le petit de l'écart minimum, et dépasse chaque témoin.
- **Conditions nettes** : chaque dépassement est repris net de la
  redistribution des préférences entre paires. Un classement qui choisit
  toujours la même sorte de chute s'accorde avec des lecteurs qui préfèrent
  cette sorte de chute, qu'il suive ou non les paires une à une : la
  redistribution conserve cette marge et détruit seulement la correspondance
  avec les textes. Le compte observé doit donc dépasser ce que la
  redistribution laisse, et non un tirage isolé, qui flotte autour de lui.
"""

from __future__ import annotations

import math
from typing import Dict, List, Mapping, Optional, Sequence, Tuple, cast

import numpy as np

#: Les deux chutes d'une paire.
CHOIX = ("y1", "y2")
#: Classement d'un instrument sur une paire : une chute, ou une égalité.
CLASSEMENTS = ("y1", "y2", "egal")
ORDRES = (1, 2)
PETIT, GRAND = "0.8b", "35b-a3b"
MODELES = (PETIT, GRAND)
GAIN, SURPRISE, MOTS = "gain_factuel", "surprise_seule", "mots_seuls"

PAIRES_MIN = 36
ECART_MIN = 8
ALPHA = 0.05
LECTEURS_MIN = 2
FAMILLES_MIN = 2
N_REDISTRIBUTIONS = 10_000

#: Conditions de la règle primaire, dans l'ordre de la fiche.
REGLE_PRIMAIRE = ("seuil", "ecart", "etiquettes_redistribuees", "surprise_seule", MOTS)

NON_CONCLUANT = "NON_CONCLUANT"
REFUTE = "REFUTE"
ACCORD_DE_MARGE = "ACCORD_DE_MARGE"
ACCORD_A_GRANDE_TAILLE = "ACCORD_A_GRANDE_TAILLE"

_SANS_AVIS = 2


def seuil(n: int, alpha: float = ALPHA) -> Optional[int]:
    """Plus petit ``k`` tel que P(Binomiale(n, 1/2) >= k) <= ``alpha``."""
    cumul = 0
    meilleur = None
    for k in range(n, -1, -1):
        cumul += math.comb(n, k)
        if cumul / 2**n > alpha:
            break
        meilleur = k
    return meilleur


def _majorites(lectures: np.ndarray) -> np.ndarray:
    """Majorité stricte ligne par ligne ; codes 0 = y1, 1 = y2, 2 = sans avis."""
    moitie = lectures.shape[1] / 2
    out = np.full(lectures.shape[0], _SANS_AVIS, dtype=np.int8)
    out[(lectures == 1).sum(axis=1) > moitie] = 1
    out[(lectures == 0).sum(axis=1) > moitie] = 0
    return out


def _indicatrices(codes: np.ndarray) -> np.ndarray:
    """Matrice ``(n, 2)`` : 1 sur la classe 0 (y1) ou 1 (y2), rien sinon."""
    return np.stack((codes == 0, codes == 1), axis=1).astype(np.int64)


def _codes(valeurs: Sequence[str], permis: Sequence[str]) -> np.ndarray:
    if any(valeur not in permis for valeur in valeurs):
        raise ValueError(f"classement hors de {tuple(permis)} : {list(valeurs)}")
    return np.array([permis.index(valeur) for valeur in valeurs], dtype=np.int8)


def _classements(cas: Sequence[Mapping[str, object]]) -> Dict[str, np.ndarray]:
    """Codes des classements de chaque instrument, une colonne par paire."""
    brut: Dict[str, List[object]] = {}
    for paire in cas:
        for rubrique in (GAIN, SURPRISE):
            valeurs = paire.get(rubrique)
            if not isinstance(valeurs, Mapping) or any(valeurs.get(m) is None for m in MODELES):
                raise ValueError(f"{paire.get('paire')} : {rubrique} doit classer pour {MODELES}")
            for modele in MODELES:
                brut.setdefault(f"{rubrique}_{modele}", []).append(valeurs[modele])
        brut.setdefault(MOTS, []).append(paire.get(MOTS))
    return {nom: _codes([str(v) for v in valeurs], CLASSEMENTS) for nom, valeurs in brut.items()}


def _lectures(
    cas: Sequence[Mapping[str, object]]
) -> Tuple[np.ndarray, Dict[str, str], List[str]]:
    """Codes des lectures en tenseur ``(paires, lecteurs, ordres)`` et familles."""
    cles: Optional[List[Tuple[str, int]]] = None
    familles: Dict[str, str] = {}
    brutes: List[List[str]] = []
    for paire in cas:
        vues: Dict[Tuple[str, int], str] = {}
        for ligne in cast(Sequence[Mapping[str, object]], paire.get("lectures", ())):
            lecteur, ordre, choix = str(ligne["lecteur"]), int(ligne["ordre"]), str(ligne["choix"])
            if (lecteur, ordre) in vues:
                raise ValueError(f"{paire.get('paire')} : {lecteur} lit déjà la paire à l'ordre {ordre}")
            if ordre not in ORDRES or choix not in (*CHOIX, "egal"):
                raise ValueError(f"{paire.get('paire')} : lecture inconnue {dict(ligne)}")
            vues[lecteur, ordre] = choix
            familles[lecteur] = str(ligne["famille"])
        if not vues or (cles is not None and sorted(vues) != cles):
            raise ValueError(f"{paire.get('paire')} : lectures différentes de la première paire")
        cles = sorted(vues)
        brutes.append([vues[cle] for cle in cles])
    assert cles is not None
    lecteurs = sorted({nom for nom, _ in cles})
    if len(lecteurs) < LECTEURS_MIN:
        raise ValueError(f"{len(lecteurs)} lecteur(s), {LECTEURS_MIN} au moins")
    if any({ordre for nom, ordre in cles if nom == lecteur} != set(ORDRES) for lecteur in lecteurs):
        raise ValueError("chaque lecteur lit chaque paire dans les deux ordres")
    if len(set(familles.values())) < FAMILLES_MIN:
        raise ValueError(f"{len(set(familles.values()))} famille(s) de lecteurs, {FAMILLES_MIN} au moins")
    codes = _codes([choix for ligne in brutes for choix in ligne], (*CHOIX, "egal"))
    return codes.reshape(len(cas), len(lecteurs), len(ORDRES)), familles, lecteurs


def analyser(
    cas: Sequence[Mapping[str, object]],
    *,
    n_reechantillons: int = N_REDISTRIBUTIONS,
    graine: int = 35130,
) -> Dict[str, object]:
    """Appliquer l'arbre de décision de la fiche aux classements et aux lectures.

    ``cas`` : une entrée par paire admise::

        {"paire": "P01",
         "lectures": [{"lecteur": "nom", "famille": "nom", "ordre": 1,
                       "choix": "y1" | "y2" | "egal"}, ...],
         "gain_factuel": {"0.8b": "y1", "35b-a3b": "y2"},
         "surprise_seule": {"0.8b": "egal", "35b-a3b": "y1"},
         "mots_seuls": "y2"}

    La préférence d'une paire est la majorité stricte de toutes ses lectures,
    les deux ordres mis en commun ; une égalité du modèle, une égalité des
    lecteurs ou l'absence de majorité n'est jamais un accord.

    ``regle_primaire`` dit si la règle publiée passe, son témoin « étiquettes
    redistribuées » étant lu comme une seule permutation, la première du
    tirage. Le verdict positif exige en outre les ``conditions_nettes`` : chaque
    dépassement doit tenir au-delà du 95e centile obtenu en redistribuant les
    préférences entre paires (``n_reechantillons`` tirages). Les quatre
    conditions nettes lisent le même tirage de permutations — un seul espace de
    redistribution — : leurs centiles ne sont pas quatre tirages indépendants.
    Le témoin « deux ordres » est un critère de bruit : l'écart entre ordres ne
    doit pas dépasser son 95e centile quand les lectures des deux ordres sont
    mises en commun puis redistribuées.
    """
    if not cas:
        raise ValueError("aucune paire")
    identifiants = [str(p.get("paire")) for p in cas]
    if len(set(identifiants)) != len(identifiants):
        raise ValueError("identifiants de paires répétés")
    n = len(cas)
    rng = np.random.default_rng(graine)

    lectures, familles, lecteurs = _lectures(cas)
    tout = _classements(cas)
    grand, petit = f"{GAIN}_{GRAND}", f"{GAIN}_{PETIT}"
    surprise_grand = f"{SURPRISE}_{GRAND}"

    pref = _majorites(lectures.reshape(n, -1))
    par_ordre = {ordre: _majorites(lectures[:, :, ordre - 1]) for ordre in ORDRES}

    def accords(classements: np.ndarray, preferences: np.ndarray) -> int:
        return int(((classements < _SANS_AVIS) & (classements == preferences)).sum())

    comptes = {nom: accords(valeurs, pref) for nom, valeurs in tout.items()}
    par_famille: Dict[str, Dict[str, int]] = {}
    for famille in sorted(set(familles.values())):
        colonnes = [i for i, nom in enumerate(lecteurs) if familles[nom] == famille]
        prefs = _majorites(lectures[:, colonnes, :].reshape(n, -1))
        par_famille[famille] = {nom: accords(valeurs, prefs) for nom, valeurs in tout.items()}

    # Accord[i, j] vaut 1 ssi le classement de la paire i égale la préférence
    # de la paire j : redistribuer les préférences revient à lire, pour chaque
    # paire i, la colonne d'une autre paire.
    noms = sorted(tout)
    matrices = np.stack([_indicatrices(tout[nom]) @ _indicatrices(pref).T for nom in noms])
    permutations = rng.permuted(np.tile(np.arange(n), (n_reechantillons, 1)), axis=1)
    nul = matrices[:, np.arange(n)[None, :], permutations].sum(axis=2)

    net: Dict[str, Dict[str, object]] = {}
    for nom, reference in (
        ("etiquettes_redistribuees", None),
        ("ecart_entre_tailles", petit),
        ("surprise_seule", surprise_grand),
        (MOTS, MOTS),
    ):
        observe = comptes[grand] - comptes[reference] if reference else comptes[grand]
        distribue = nul[noms.index(grand)] - (nul[noms.index(reference)] if reference else 0)
        net[nom] = {"observe": observe, "p95_redistribution": float(np.quantile(distribue, 0.95))}
        net[nom]["ok"] = bool(observe > net[nom]["p95_redistribution"] + 1e-12)  # type: ignore[operator]

    k = seuil(n)
    regle_primaire: Dict[str, object] = dict(
        zip(
            REGLE_PRIMAIRE,
            (
                comptes[grand] >= (k if k is not None else n + 1),
                comptes[grand] - comptes[petit] >= ECART_MIN,
                comptes[grand] > int(nul[noms.index(grand)][0]),
                comptes[grand] > comptes[surprise_grand],
                comptes[grand] > comptes[MOTS],
            ),
        )
    )
    en_echec = [nom for nom in REGLE_PRIMAIRE if not regle_primaire[nom]]
    regle_primaire["passe"] = not en_echec

    empile = lectures.reshape(n, -1)
    moitie = empile.shape[1] // 2
    tirages = rng.permuted(np.tile(empile, (n_reechantillons, 1, 1)), axis=2)
    premier = _majorites(tirages[:, :, :moitie].reshape(-1, moitie))
    second = _majorites(tirages[:, :, moitie:].reshape(-1, moitie))
    ecart_nul = (premier != second).reshape(n_reechantillons, n).mean(axis=1)
    # Lecture littérale du témoin « deux ordres » : le grand modèle s'accorde
    # avec les lecteurs plus que les deux ordres ne s'accordent entre eux.
    accord_entre_ordres = int(((par_ordre[1] < _SANS_AVIS) & (par_ordre[1] == par_ordre[2])).sum())
    bruit: Dict[str, object] = {
        "ecart_entre_ordres": float((par_ordre[1] != par_ordre[2]).mean()),
        "accord_entre_ordres": accord_entre_ordres,
        "depasse": bool(comptes[grand] > accord_entre_ordres),
        "p95_bruit": float(np.quantile(ecart_nul, 0.95)),
    }
    bruit["ok"] = bruit["ecart_entre_ordres"] <= bruit["p95_bruit"] + 1e-12  # type: ignore[operator]

    non_net = [nom for nom, valeur in net.items() if not valeur["ok"]]
    if n < PAIRES_MIN:
        verdict, raison = NON_CONCLUANT, f"{n} paires, {PAIRES_MIN} au moins"
    elif not bruit["ok"]:
        verdict, raison = NON_CONCLUANT, "les deux ordres de lecture divergent au-delà du bruit"
    elif en_echec:
        verdict, raison = REFUTE, "la règle primaire échoue : " + ", ".join(en_echec)
    elif non_net:
        verdict, raison = ACCORD_DE_MARGE, (
            "la règle primaire passe sans tenir net de la redistribution : " + ", ".join(non_net)
        )
    else:
        verdict, raison = ACCORD_A_GRANDE_TAILLE, (
            f"règle primaire et conditions nettes tenues sur {n} paires"
        )
    return {
        "n_paires": n,
        "seuil": k,
        "paires_departagees": int((pref < _SANS_AVIS).sum()),
        "accords": comptes,
        "par_famille": par_famille,
        "par_ordre": {str(ordre): accords(tout[grand], prefs) for ordre, prefs in par_ordre.items()},
        "regle_primaire": regle_primaire,
        "conditions_nettes": net,
        "bruit_ordres": bruit,
        "verdict": verdict,
        "raison": raison,
    }
