"""Axe 3 de l'arc #20300 pour ICT-16 (MDL / code en deux parties).

Ce que le carnet fait deja (section 6bis)
-----------------------------------------
`ICT-16-MDLTwoPartCode-Python.ipynb` mesure l'instrument de selection d'ordre
sur un **jouet** : une chaine de Markov d'ordre 2 bruitee (20 % de bruit),
alphabet `K = 4`, `N = 1000` symboles. Quatre portes y sont rapportees **en
taux** sur 20 graines : G1 (temoin positif, l'ordre vrai 2 est retrouve),
G2 (temoin negatif, le MDL ne fabrique jamais de structure sur un nul i.i.d.),
G3 (le controle NLL held-out coincide avec le MDL), G4 (le nul fait tomber
les deux controles sur 0).

Le critere 3 de #20300 demande la suite : *le meme phenomene mesure sur un
modele non jouet donne-t-il la meme lecture ?* Sur ce carnet, le critere 3
est reste **nomme** avec une contrainte erronee ("GPU hors de ce siege") :
une comparaison d'echelle d'un instrument de selection d'ordre n'a rien
d'un GPU -- ce qui manque, c'est une source **reelle**, pas une machine.

Ce que ce harnais mesure
------------------------
Le **meme instrument** (`ict.mdl.fit_markov_order`, le module du carnet, pas
une reecriture) sur une source **reelle** : de la prose du depot, lue depuis
le depot lui-meme (donc re-derivable du depot seul, l'empreinte du corpus
etant portee dans l'artefact). Trois regimes :

- **A -- le jouet** (temoignage de reference) : le protocole 6bis est rejoue
  avec le meme code, pour verifier que le harnais rend les memes taux que le
  carnet (G1 = G2 = G3 = 100 %).
- **B -- la source reelle, alphabet complet** : la question de l'echelle.
- **C -- la meme source reelle, lexique restreint** (on ne garde que les
  `V` tokens les plus frequents, la sequence restante garde son ordre) : la
  question du regime de denombrement.
- **D -- le balayage du regime** : sur chaque source reelle, la taille du
  lexique `V` est balayee (16 a 128) a **ordre maximal fixe** (1), de sorte
  que la seule chose qui bouge soit le regime `n_apprentissage / V`. C'est ce
  balayage qui **encadre** le seuil au lieu de le poser a la main.

Chaque regime a **deux temoins negatifs apparies** : une **permutation
aleatoire de la meme source** -- memes tokens, meme marginale, meme longueur,
seule la structure d'ordre disparait -- et un **nul i.i.d. apparié a la
marginale** (meme loi de frequences sur le meme alphabet, aucun ordre). Un
instrument qui y selectionne un ordre > 0 fabrique de la structure.

Le nul i.i.d. **uniforme** sur le meme alphabet reste en **diagnostic** : il
n'est pas apparié a la marginale de la source (qui est en Zipf), et son taux
de faux positifs mesure ce que l'instrument fait sur un nul *non apparié*.
Il ne peut donc pas **decider** de la discrimination : mesure, il la ferme
au-dessus de V=64 alors que la structure reelle est encore vue.

Ce qui transite et ce qui ne transite pas est **mesure** (taux par porte, sur
plusieurs fenetres) -- jamais suppose. Le regime de denombrement
(`n / V**k`, le regime que le module lui-meme documente comme instable) est
affiche avec les taux : c'est lui qui explique la lecture.

Usage
-----
    python MyIA.AI.Notebooks/IIT/ICT-Series/scripts/ict16_axe3_non_jouet.py
    python .../ict16_axe3_non_jouet.py --json
    python .../ict16_axe3_non_jouet.py --robustesse   # bande sur 6 graines

Ecrit un artefact date dans `ICT-Series/results/ict16/axe3_non_jouet.json`.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import re
import sys
from datetime import datetime, timezone
from pathlib import Path

import numpy as np

# --- le module du carnet : l'instrument mesure, pas une reecriture ---------
RACINE = Path(__file__).resolve().parents[4]
sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from ict import mdl as M  # noqa: E402

# --- les corpus : de la prose REELLE du depot ------------------------------
CORPUS = (
    ("reel_court", "CONTRIBUTING.md"),
    ("reel_long", "docs/reference/pr-review-context.md"),
)

# --- protocole -------------------------------------------------------------
K_JOUET = 4            # alphabet du jouet du carnet (6bis)
N_JOUET = 1000         # longueur du jouet
GRAINES_JOUET = 20     # comme le carnet
FENETRES_REEL = 5      # fenetres distinctes sur la source reelle
N_FENETRE = 4000       # longueur maximale d'une fenetre reelle
V_LEXIQUE = 32         # taille du lexique restreint (regime C)
V_BALAYAGE = (16, 24, 32, 48, 64, 96, 128)   # balayage du regime de denombrement

_MOT = re.compile(r"[a-z0-9]+")


def sha256(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def tokenize(text: str) -> list[str]:
    """Mots normalises (minuscules, alphanumeriques) -- l'alphabet du corpus."""
    return _MOT.findall(text.lower())


def lire_corpus(rel: str) -> tuple[list[str], str]:
    """Prose du depot -> jetons. Renvoie (jetons, sha256 du fichier)."""
    path = RACINE / rel
    return tokenize(path.read_text(encoding="utf-8")), sha256(path)


def source_iid(n: int, v: int, rng) -> list[int]:
    """Suite i.i.d. **uniforme** sur un alphabet de `v` etats.

    Ce n'est PAS un temoin apparié : la marginale de la source reelle est
    en Zipf, celle-ci est plate. Le taux de faux positifs qu'elle produit
    mesure donc ce que fait l'instrument sur un nul *non apparié* -- utile
    comme **diagnostic**, mais incapable de **decider** de la
    discrimination. Le temoin qui decide est `source_iid_marginale`.

    (Le jouet du carnet garde ce temoin : son G2 est defini ainsi.)
    """
    return [int(x) for x in rng.integers(0, v, size=n)]


def source_iid_marginale(jetons: list, rng) -> list:
    """Nul i.i.d. **apparié a la marginale** de la source.

    Meme alphabet, meme loi de frequence (tirage i.i.d. **avec
    remplacement** selon les frequences observees), mais **aucune structure
    d'ordre** : c'est le meme null que la permutation, mais reechantillone
    plutot que permute -- la permutation preserve le *multiset* exact,
    celui-ci preserve la *loi*.

    C'est le temoin qui decide de la discrimination : un instrument qui y
    selectionne un ordre > 0 fabrique de la structure.
    """
    if not jetons:
        return []
    comptes: dict = {}
    for t in jetons:
        comptes[t] = comptes.get(t, 0) + 1
    symboles = list(comptes)
    poids = np.array([comptes[s] for s in symboles], dtype=float)
    poids /= poids.sum()
    tirages = rng.choice(len(symboles), size=len(jetons), p=poids)
    return [symboles[i] for i in tirages]


def source_permutee(jetons: list[str], rng) -> list[str]:
    """Permutation aleatoire de la source : meme marginale, ordre detruit.

    C'est le temoin negatif APPARIE : il ne change ni l'alphabet, ni la
    distribution marginale, ni la longueur -- seule la structure d'ordre
    disparaît. Un instrument qui y selectionne un ordre > 0 en fabrique.
    """
    perm = list(jetons)
    rng.shuffle(perm)
    return perm


def fenetres(jetons: list[str], n: int, k: int) -> list[list[str]]:
    """`k` fenetres de longueur `n`, a decalages deterministes et distincts.

    **La longueur effective est bornee** : `n = max(2, min(n, len(jetons) // 2))`
    -- une fenetre ne prend jamais plus de la moitie du corpus, et jamais
    moins de deux jetons. Cette borne **depend du corpus** : sur
    `CONTRIBUTING.md` (518 jetons) les fenetres font 259 jetons, sur le
    lexique restreint de `pr-review-context.md` elles font 1 540. Le
    regime `n_apprentissage / V` depend donc autant de cette borne que du
    corpus lui-meme : c'est mesure, pas suppose.
    """
    n = max(2, min(n, len(jetons) // 2))
    pas = max(1, (len(jetons) - n) // max(1, k - 1))
    return [jetons[i * pas: i * pas + n] for i in range(k)]


def lexique_frequent(jetons: list[str], v: int) -> list[str]:
    """Les `v` tokens les plus frequents, les autres **supprimes**.

    On ne remplace pas les rares par un symbole hors-vocabulaire : ce
    symboleunique porterait 70 % de la masse et ecraserait la structure
    qu'on veut mesurer. On garde donc la sous-sequence des tokens
    frequents, dont l'ordre relatif est preserve.
    """
    comptes: dict[str, int] = {}
    for t in jetons:
        comptes[t] = comptes.get(t, 0) + 1
    gardes = set(sorted(comptes, key=lambda t: (-comptes[t], t))[:v])
    return [t for t in jetons if t in gardes]


def max_order_derive(n_train: int, v: int, seuil: float = 3.0) -> int:
    """Le plus grand ordre evaluable SANS sortir du regime de denombrement.

    Le module documente lui-meme l'instabilite : « sous n tres petit devant
    k_states**order, l'ordre eleve peut donc gagner par chance ». On ne
    l'evalue donc que si, sur la moitie d'apprentissage, chaque contexte
    recoit au moins `seuil` observations. C'est une regle derivee du regime,
    pas un ordre choisi a la main.
    """
    k = 1
    for kk in range(1, 9):
        if n_train / v ** kk >= seuil:
            k = kk
    return k


def mesurer(jetons: list[str], max_order: int) -> dict:
    """Une mesure : le MEME appel que fait la cellule 6bis du carnet."""
    res = M.fit_markov_order(jetons, max_order=max_order)
    return {
        "best_mdl_order": int(res["best_mdl_order"]),
        "best_nll_order": int(res["best_nll_order"]),
        "k_states": int(res["k_states"]),
    }


def _taux(mesures: list[dict], cle: str, valeur: int) -> float:
    return sum(1 for m in mesures if m[cle] == valeur) / max(1, len(mesures))


def regime(source: list[str], max_order: int | None, n_fenetre: int,
           n_fenetres: int, graine: int) -> dict:
    """Une source, ses temoins negatifs, et les taux.

    Quatre series mesurees, toutes avec `M.fit_markov_order` :
      - `reel`     : les fenetres de la source ;
      - `permute`  : la meme source, permutee (temoin apparié au multiset) ;
      - `iid_marge`: nul i.i.d. reechantillonne sur la **marginale** de la
                     fenetre (temoin apparié a la loi) -- c'est lui qui
                     **decide** de la discrimination ;
      - `iid_unif` : nul i.i.d. **uniforme** (temoin NON apparié) -- garde en
                     diagnostic : son taux de faux positifs mesure ce que
                     fait l'instrument sur un nul de marginale plate.
    """
    rng = np.random.default_rng(graine)
    alphabet = len(set(source))
    fen = fenetres(source, n_fenetre, n_fenetres)
    if max_order is None:
        # l'ordre maximal est DERIVE du regime de denombrement : on n'evalue
        # un ordre que si chaque contexte recoit au moins 3 observations sur
        # la moitie d'apprentissage (le module documente l'instabilite sinon).
        max_order = max_order_derive(len(fen[0]) // 2, alphabet)

    serie_reel = [mesurer(f, max_order) for f in fen]
    serie_perm = [mesurer(source_permutee(f, rng), max_order) for f in fen]
    serie_marge = [mesurer(source_iid_marginale(f, rng), max_order) for f in fen]
    serie_unif = [mesurer(source_iid(len(f), alphabet, rng), max_order) for f in fen]

    return {
        "alphabet": alphabet,
        "n": len(source),
        "n_fenetre": len(fen[0]) if fen else 0,
        "n_fenetres": len(fen),
        "max_order": max_order,
        "regime_denombrement": {
            "n_apprentissage": len(fen[0]) // 2 if fen else 0,
            "n_apprentissage_sur_V": round((len(fen[0]) // 2) / alphabet, 2) if fen else 0,
            "par_ordre": {
                f"n_app/V**{k}": round((len(fen[0]) // 2) / alphabet ** k, 2)
                for k in range(1, max_order + 1)
            },
        },
        "reel": {
            "ordres_mdl": sorted({m["best_mdl_order"] for m in serie_reel}),
            "ordre_mdl_par_fenetre": [m["best_mdl_order"] for m in serie_reel],
            "taux_ordre_0": _taux(serie_reel, "best_mdl_order", 0),
            "ordre_nll_par_fenetre": [m["best_nll_order"] for m in serie_reel],
            "mdl_coincide_nll": sum(1 for m in serie_reel
                                   if m["best_mdl_order"] == m["best_nll_order"])
            / len(serie_reel),
        },
        "permute": {
            "ordres_mdl": sorted({m["best_mdl_order"] for m in serie_perm}),
            "taux_ordre_0": _taux(serie_perm, "best_mdl_order", 0),
        },
        # le temoin qui DECIDE : nul apparié a la loi marginale
        "iid_marge": {
            "ordres_mdl": sorted({m["best_mdl_order"] for m in serie_marge}),
            "taux_ordre_0": _taux(serie_marge, "best_mdl_order", 0),
        },
        # le temoin NON apparié, garde en diagnostic
        "iid_unif": {
            "ordres_mdl": sorted({m["best_mdl_order"] for m in serie_unif}),
            "taux_ordre_0": _taux(serie_unif, "best_mdl_order", 0),
        },
    }


def balayage_regime(jetons: list[str], n_fenetre: int, n_fenetres: int,
                    graine: int) -> list[dict]:
    """Balaye le regime de denombrement sur UN SEUL corpus reel.

    La seule variable est la taille du lexique `V` ; l'ordre maximal est
    **fixe a 1** partout, pour que la seule chose qui bouge soit le regime de
    denombrement `n_apprentissage / V`. On mesure la discrimination a chaque
    pas : le seuil cherche est alors encadre par plusieurs points mesures,
    pas par un seul.
    """
    points: list[dict] = []
    for v in V_BALAYAGE:
        source = lexique_frequent(jetons, v)
        reg = regime(source, 1, n_fenetre, n_fenetres, graine)
        d = _discrimination(reg)
        points.append({
            "V_cible": v,
            "alphabet": reg["alphabet"],
            "max_order": reg["max_order"],
            "n_apprentissage": reg["regime_denombrement"]["n_apprentissage"],
            "n_apprentissage_sur_V": reg["regime_denombrement"]["n_apprentissage_sur_V"],
            **d,
        })
    return points


def regime_jouet(graines: int, n: int, k: int) -> dict:
    """Le jouet du carnet, rejoue avec le MEME protocole (temoignage)."""

    def _ordre2_noisy(nn: int, kk: int, rng, p_peak: float = 0.8):
        s = [int(rng.integers(0, kk)), int(rng.integers(0, kk))]
        for _ in range(nn - 2):
            peak = (s[-1] + s[-2]) % kk
            s.append(peak if rng.random() < p_peak else int(rng.integers(0, kk)))
        return s

    g1 = g2 = g3 = 0
    for i in range(graines):
        rng = np.random.default_rng(20261119 + i)
        r_struct = mesurer(_ordre2_noisy(n, k, rng), 4)
        r_null = mesurer(source_iid(n, k, np.random.default_rng(20261119 + i + 1000000)), 4)
        g1 += (r_struct["best_mdl_order"] == 2)
        g2 += (r_null["best_mdl_order"] == 0)
        g3 += (r_struct["best_mdl_order"] == r_struct["best_nll_order"])
    return {
        "alphabet": k,
        "n": n,
        "graines": graines,
        "regime_denombrement": {f"n/V**{kk}": round(n / k ** kk, 2) for kk in range(1, 5)},
        "G1_temoin_positif": g1 / graines,
        "G2_temoin_negatif": g2 / graines,
        "G3_coincidence": g3 / graines,
    }


def _discrimination(reg: dict) -> dict:
    """L'instrument distingue-t-il encore la source de ses temoins ?

    Trois conditions, toutes mesurees :
      - sur la source, il selectionne un ordre > 0 (la structure est vue) ;
      - sur la PERMUTATION (structure d'ordre detruite, multiset intact), il
        retombe sur 0 dans toutes les fenetres ;
      - sur le nul i.i.d. **apparié a la marginale** (meme loi de
        frequence, aucun ordre), il retombe sur 0 aussi.

    Le nul i.i.d. **uniforme** n'est pas apparié : la marginale de la prose
    est en Zipf, celle d'un nul uniforme est plate. Son taux de faux
    positifs est reporte en diagnostic (`taux_iid_unif_ordre_0`) -- il
    mesure ce que fait l'instrument sur un nul non apparié, et ne peut donc
    pas decider de la discrimination.
    """
    reels = reg["reel"]["ordre_mdl_par_fenetre"]
    voit = sum(1 for o in reels if o > 0) > len(reels) / 2
    permute_nul = reg["permute"]["taux_ordre_0"] == 1.0
    iid_nul = reg["iid_marge"]["taux_ordre_0"] == 1.0
    if not voit:
        cause = "structure non vue sur la source reelle"
    elif not permute_nul:
        cause = "l'instrument se declenche sur la permutation appariée"
    elif not iid_nul:
        cause = "l'instrument se declenche sur le nul i.i.d. apparié a la marginale"
    else:
        cause = ""
    return {
        "discrimination": bool(voit and permute_nul and iid_nul),
        "voit_la_structure": voit,
        "taux_permute_ordre_0": reg["permute"]["taux_ordre_0"],
        "taux_iid_marge_ordre_0": reg["iid_marge"]["taux_ordre_0"],
        "taux_iid_unif_ordre_0": reg["iid_unif"]["taux_ordre_0"],
        "ordres_reel": reels,
        "cause_echec": cause,
    }


def _cle_regime(p: dict) -> tuple:
    """L'identite d'un regime mesure.

    Deux points sont le **meme regime** quand ils portent le meme corpus,
    le meme alphabet, le meme ordre maximal et le meme regime de
    denombrement. C'est ce qui permet de reconnaitre un doublon sans le
    nommer a la main.
    """
    return (p["corpus"], p["alphabet"], p["max_order"], p["n_apprentissage_sur_V"])


def _dedoublonner(points: list[dict]) -> tuple[list[dict], list[dict]]:
    """Retire les regimes comptes deux fois, en designant le doublon.

    `lexique_restreint` (V=32, ordre maximal derive du regime) et
    `balayage_V32` (V=32, ordre maximal fixe a 1) mesurent le meme
    regime des que l'ordre derive vaut 1 -- ce que le harnais mesure.
    Compter les deux gonflerait le nombre de regimes tenus : le doublon
    est **designe**, jamais supprime en silence.
    """
    vus: dict[tuple, dict] = {}
    distincts: list[dict] = []
    doublons: list[dict] = []
    for p in points:
        cle = _cle_regime(p)
        if cle in vus:
            doublons.append({
                "corpus": p["corpus"],
                "regime": p["regime"],
                "doublon_de": vus[cle]["regime"],
                "n_apprentissage_sur_V": p["n_apprentissage_sur_V"],
            })
            continue
        vus[cle] = p
        distincts.append(p)
    return distincts, doublons


def verdict(points: list[dict]) -> dict:
    """Verdict DERIVE des taux mesures -- jamais pose a la main.

    La variable explicative n'est pas la source : c'est le **regime de
    denombrement** `n_apprentissage / V`. Un regime ou l'instrument voit la
    structure reelle ET retombe sur 0 sur ses deux temoins vaut une
    discrimination ; sinon l'instrument ne separe pas la source de son
    temoin apparié.

    Le seuil est **encadre** : le plus grand regime qui echoue et le plus petit
    qui tient. Si les deux se recouvrent, on le dit -- un seuil qui n'est pas
    monotone n'est pas un seuil.

    Le sens de la monotonie est **croissant** : le long des regimes ranges par
    regime croissant, la discrimination doit s'allumer une fois et ne jamais
    s'eteindre. C'est le sens qu'impose la physique de l'instrument : la
    condition « n_app >> 4^k » est **croissante** en n_app/V, donc un seuil
    est une discrimination qui s'allume quand le regime croit (et `ict/mdl.py`
    documente qu'a regime trop pauvre l'ordre eleve peut gagner par chance).
    Parcourir les regimes dans le sens **decroissant** certifiait la forme
    inverse -- celle que la physique contredit -- et rejetait la forme attendue
    d'un seuil : le drapeau ne decidait donc pas « bande ou seuil ».
    """
    ordonnes = sorted(points, key=lambda p: p["n_apprentissage_sur_V"])
    tiennent = [p for p in ordonnes if p["discrimination"]]
    echouent = [p for p in ordonnes if not p["discrimination"]]
    seuil_bas = min((p["n_apprentissage_sur_V"] for p in tiennent), default=0.0)
    seuil_haut = max((p["n_apprentissage_sur_V"] for p in echouent), default=0.0)
    # monotonie : le long des regimes ranges par regime CROISSANT, la
    # discrimination doit s'allumer une fois et ne jamais s'eteindre.
    allume = False
    monotone = True
    for p in ordonnes:
        if p["discrimination"]:
            allume = True
        elif allume:
            monotone = False
            break

    if tiennent and not echouent:
        lecture = ("L'axe 3 TIENT dans tous les regimes mesures : l'instrument voit la "
                   "structure reelle et la retire sur ses deux temoins.")
    elif tiennent:
        # la bande mesuree, et les deux cotes de la bande
        bas = [p for p in echouent if p["n_apprentissage_sur_V"] < seuil_bas]
        haut = [p for p in echouent if p["n_apprentissage_sur_V"] > seuil_bas]

        def _cotes(cases: list[dict]) -> str:
            """Les causes d'echec, groupees par corpus (une cause par corpus)."""
            par_corpus: dict[str, list[str]] = {}
            for p in cases:
                if p["cause_echec"]:
                    par_corpus.setdefault(p["corpus"], [])
                    if p["cause_echec"] not in par_corpus[p["corpus"]]:
                        par_corpus[p["corpus"]].append(p["cause_echec"])
            return " ; ".join(f"{c} : {', '.join(v)}" for c, v in par_corpus.items())

        max_par_corpus: dict[str, float] = {}
        for p in points:
            max_par_corpus[p["corpus"]] = max(max_par_corpus.get(p["corpus"], 0.0),
                                              p["n_apprentissage_sur_V"])
        n_atteint_pas = [c for c, m in max_par_corpus.items() if m < seuil_bas]
        max_tenu = max((p["n_apprentissage_sur_V"] for p in tiennent), default=0.0)
        if monotone:
            # la discrimination s'allume en croissant le regime et ne s'eteint
            # plus : c'est un SEUIL, pas une bande.
            forme_zone = "le seuil"
            lecture = (f"L'axe 3 NE SE TRANSPORTE PAS inconditionnellement : la discrimination "
                       f"s'allume a partir de n_apprentissage/V = {seuil_bas} et ne s'eteint plus "
                       f"jusqu'a {max_tenu} : c'est un **seuil**, pas une bande.")
        elif bas and haut:
            # la bande : elle echoue des deux cotes.
            forme_zone = "la bande"
            lecture = (f"L'axe 3 NE SE TRANSPORTE PAS inconditionnellement : la discrimination "
                       f"ne tient que dans une **bande** du regime de denombrement "
                       f"(n_apprentissage/V entre {seuil_bas} et {max_tenu}), "
                       f"et elle echoue des deux cotes.")
        else:
            # la discrimination s'eteint quand le regime croit : elle ne suit
            # pas une loi de seuil (les echecs sont tous au-dessus).
            forme_zone = "la zone de discrimination"
            lecture = (f"L'axe 3 NE SE TRANSPORTE PAS inconditionnellement : la discrimination "
                       f"s'eteint quand le regime de denombrement croit (elle tient a "
                       f"n_apprentissage/V = {seuil_bas} et echoue au-dela jusqu'a "
                       f"{max((p['n_apprentissage_sur_V'] for p in haut), default=0.0)}) : "
                       f"l'instrument ne voit la structure que dans les regimes les plus "
                       f"pauvres en contexts, ce n'est pas un seuil.")
        if bas:
            lecture += (f" En dessous (jusqu'a {min(p['n_apprentissage_sur_V'] for p in bas)})"
                        f" : {_cotes(bas)}.")
        if haut:
            lecture += (f" Au-dessus (jusqu'a {max(p['n_apprentissage_sur_V'] for p in haut)})"
                        f" : {_cotes(haut)}.")
        if n_atteint_pas:
            lecture += (f" Le(s) corpus qui n'atteignent pas {forme_zone} "
                        f"({', '.join(n_atteint_pas)} : n_app/V max = "
                        f"{', '.join(str(max_par_corpus[c]) for c in n_atteint_pas)})"
                        f" ne peuvent donc pas recevoir le verdict du jouet.")
        lecture += (" Le verdict SAIN du jouet est donc une lecture **conditionnelle**, "
                    "et la condition est le regime de denombrement, pas la source.")
    else:
        lecture = ("L'axe 3 NE TIENT dans aucun regime mesure : l'instrument ne separe "
                   "la source reelle de son temoin apparié dans aucun des regimes "
                   "explores (n_apprentissage/V de "
                   f"{ordonnes[0]['n_apprentissage_sur_V']} a "
                   f"{ordonnes[-1]['n_apprentissage_sur_V']}).")

    return {
        "points": ordonnes,
        "n_regimes_tenus": len(tiennent),
        "n_regimes_echoues": len(echouent),
        "seuil_bas_tenu": seuil_bas,
        "seuil_haut_tenu": max((p["n_apprentissage_sur_V"] for p in tiennent), default=0.0),
        "seuil_haut_echoue": seuil_haut,
        "monotone": monotone,
        "lecture": lecture,
    }


GRAINES_ROBUSTESSE = (11, 1, 2, 3, 4, 5)


def robustesse_bande(graines: tuple[int, ...] = GRAINES_ROBUSTESSE) -> dict:
    """La bande tient-elle sur d'autres graines que celle du harnais ?

    Une graine fixe ne prouve pas une bande : elle prouve un point. On
    rejoue le balayage du regime de denombrement sur plusieurs graines et
    on regarde quels `(corpus, V)` discriminent a **chaque** tirage -- le
    noyau de la bande est ce qui survit a tous les tirages.

    Mesure en memoire : n'ecrit pas l'artefact.
    """
    par_graine: dict[int, list[str]] = {}
    for graine in graines:
        tenus: list[str] = []
        for cle, rel in CORPUS:
            jetons, _ = lire_corpus(rel)
            for pt in balayage_regime(jetons, N_FENETRE, FENETRES_REEL, graine):
                if pt["discrimination"]:
                    tenus.append(f"{cle}/V{pt['V_cible']}")
        par_graine[graine] = tenus
    if not par_graine:
        return {"graines": [], "noyau": [], "vues_au_moins_une_graine": []}
    noyau = set(par_graine[graines[0]])
    vues = set(par_graine[graines[0]])
    for g in graines[1:]:
        noyau &= set(par_graine[g])
        vues |= set(par_graine[g])
    return {
        "graines": list(graines),
        "discriminants_par_graine": {str(g): v for g, v in par_graine.items()},
        "noyau": sorted(noyau),
        "vues_au_moins_une_graine": sorted(vues),
    }


def main(argv: list[str] | None = None) -> int:
    p = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    p.add_argument("--json", action="store_true", help="sortie JSON")
    p.add_argument("--robustesse", action="store_true",
                   help="rejoue la bande sur plusieurs graines et l'ecrit dans l'artefact")
    args = p.parse_args(argv)

    rapport: dict = {
        "genere_at": datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "instrument": "ict.mdl.fit_markov_order",
        "issue": 20300,
        "carnet": "ICT-16-MDLTwoPartCode-Python.ipynb",
        "jouet": regime_jouet(GRAINES_JOUET, N_JOUET, K_JOUET),
    }

    for cle, rel in CORPUS:
        jetons, empreinte = lire_corpus(rel)
        rapport[cle] = {
            "fichier": rel,
            "sha256": empreinte,
            "jetons": len(jetons),
            # alphabet complet : l'ordre 1 est le seul evaluable -- a l'ordre 2,
            # le code en deux parties facture V**2 contextes x V cibles, soit
            # 2,7e8 cellules a V=644 : l'instrument n'est pas applicable
            # au-dela de l'ordre 1 sur un alphabet reel.
            "alphabet_complet": regime(jetons, 1, N_FENETRE, FENETRES_REEL, 11),
            "lexique_restreint": regime(lexique_frequent(jetons, V_LEXIQUE), None,
                                        N_FENETRE, FENETRES_REEL, 11),
            "balayage": balayage_regime(jetons, N_FENETRE, FENETRES_REEL, 11),
        }

    # --- les points mesures : un par regime, tous comparables --------------
    points: list[dict] = []
    for cle, _ in CORPUS:
        for nom in ("alphabet_complet", "lexique_restreint"):
            reg = rapport[cle][nom]
            d = _discrimination(reg)
            points.append({
                "corpus": cle,
                "regime": nom,
                "V_cible": reg["alphabet"],
                "alphabet": reg["alphabet"],
                "max_order": reg["max_order"],
                "n_apprentissage_sur_V": reg["regime_denombrement"]["n_apprentissage_sur_V"],
                **d,
            })
        for pt in rapport[cle]["balayage"]:
            points.append({"corpus": cle, "regime": f"balayage_V{pt['V_cible']}", **pt})
    points_distincts, doublons = _dedoublonner(points)
    rapport["points"] = points
    rapport["points_distincts"] = points_distincts
    rapport["doublons"] = doublons
    rapport["verdict"] = verdict(points_distincts)
    if args.robustesse:
        rapport["robustesse"] = robustesse_bande()
    if doublons:
        rapport["verdict"]["lecture"] += (
            " ("
            + str(len(doublons))
            + " regime(s) mesure(s) deux fois ont ete dedoublonnes : "
            + ", ".join(f"{d['corpus']}/{d['regime']} == {d['doublon_de']}" for d in doublons)
            + ")"
        )

    if args.json:
        print(json.dumps(rapport, indent=2, ensure_ascii=False))
    else:
        _afficher(rapport)

    out = RACINE / "MyIA.AI.Notebooks/IIT/ICT-Series/results/ict16/axe3_non_jouet.json"
    out.parent.mkdir(parents=True, exist_ok=True)
    out.write_text(json.dumps(rapport, indent=2, ensure_ascii=False) + "\n",
                   encoding="utf-8")
    print(f"\nartefact -> {out}")
    return 0


def _afficher(r: dict) -> None:
    j = r["jouet"]
    print("Temoinage -- le jouet du carnet (protocole 6bis rejoue) :")
    print(f"  G1 temoin positif (ordre vrai 2 retrouve) : {j['G1_temoin_positif']:.0%}")
    print(f"  G2 temoin negatif (nul i.i.d. -> ordre 0)  : {j['G2_temoin_negatif']:.0%}")
    print(f"  G3 MDL et NLL coincident sur la structure   : {j['G3_coincidence']:.0%}")
    print(f"  regime de denombrement : {j['regime_denombrement']}")

    for cle, _ in CORPUS:
        b = r[cle]
        print(f"\nSource reelle -- {b['fichier']} ({b['jetons']} jetons, sha256 {b['sha256'][:12]})")
        for nom in ("alphabet_complet", "lexique_restreint"):
            reg = b[nom]
            print(f"  [{nom}] alphabet={reg['alphabet']} n={reg['n']} "
                  f"fenetres={reg['n_fenetres']}x{reg['n_fenetre']} max_order={reg['max_order']}")
            print(f"      regime de denombrement : {reg['regime_denombrement']}")
            print(f"      source reelle     : ordres MDL vus {reg['reel']['ordres_mdl']} "
                  f"(par fenetre {reg['reel']['ordre_mdl_par_fenetre']})")
            print(f"      permute (apparié) : ordres MDL vus {reg['permute']['ordres_mdl']} "
                  f"-- taux d'ordre 0 : {reg['permute']['taux_ordre_0']:.0%}")
            print(f"      i.i.d. apparié (marginale) -- taux d'ordre 0 : "
                  f"{reg['iid_marge']['taux_ordre_0']:.0%}   (decide)")
            print(f"      i.i.d. uniforme (non apparié) -- taux d'ordre 0 : "
                  f"{reg['iid_unif']['taux_ordre_0']:.0%}   (diagnostic)")
        bal = b["balayage"]
        if bal:
            detail = " | ".join(
                f"V={p['V_cible']} n/V={p['n_apprentissage_sur_V']:.1f} "
                f"{'TIENT' if p['discrimination'] else 'echoue'}" for p in bal)
            print(f"  balayage du regime de denombrement : {detail}")

    print("\nVerdict axe 3 -- un point par regime, la variable explicative etant "
          "n_apprentissage/V :")
    print(f"  {'corpus':<12}{'regime':<20}{'V':>6}{'n_app/V':>9}  discrimination")
    for pt in r["verdict"]["points"]:
        print(f"  {pt['corpus']:<12}{pt['regime']:<20}{pt['alphabet']:>6}"
              f"{pt['n_apprentissage_sur_V']:>9}  {pt['discrimination']}"
              f"  (reel {pt['ordres_reel']}, permute->0 {pt['taux_permute_ordre_0']:.0%}, "
              f"i.i.d. apparié->0 {pt['taux_iid_marge_ordre_0']:.0%}, "
              f"i.i.d. uniforme->0 {pt['taux_iid_unif_ordre_0']:.0%})"
              + (f"  <- {pt['cause_echec']}" if pt.get("cause_echec") else ""))
    print(f"\n{r['verdict']['lecture']}")
    print(f"  monotonie de la discrimination : {r['verdict']['monotone']} "
          f"(sens CROISSANT : une lampe qui s'allume en croissant le regime et ne "
          f"s'eteint plus = un seuil ; une lampe qui s'eteint = une bande, pas un seuil)")
    for d in r.get("doublons", []):
        print(f"  doublon retire : {d['corpus']}/{d['regime']} == {d['doublon_de']}")
    rob = r.get("robustesse")
    if rob:
        print(f"  robustesse sur les graines {rob['graines']} : "
              f"noyau = {', '.join(rob['noyau']) or '(vide)'}")


if __name__ == "__main__":
    raise SystemExit(main())
