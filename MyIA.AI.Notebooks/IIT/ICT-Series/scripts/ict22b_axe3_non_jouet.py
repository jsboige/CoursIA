"""ICT-22b : le moteur d'intervention sur des modèles appris de données réelles.

Critère 3 de #20300. Le carnet ICT-22b juge le moteur (``ict/causal_engine``) sur
un banc synthétique où la règle causale est connue par construction. Ce script
rejoue la même discipline sur deux jeux réels, où aucune cible causale n'est
donnée : les cibles sont choisies sur le seul jeu d'apprentissage, puis les
interventions sont mesurées sur le jeu de test.

Bancs :

* ``synthetique`` : témoin positif, même génération que le carnet ;
* ``synthetique_cible_bruit`` : témoin négatif, deux features non causales du
  même banc sont désignées comme cibles ;
* ``cancer_sein`` : mesures de noyaux cellulaires (scikit-learn), 30 features
  fortement corrélées ;
* ``chiffres_3_8`` : images 8x8 des chiffres 3 et 8 (scikit-learn), les pixels
  constants sur l'apprentissage sont retirés.

Cible : les deux features de plus forte corrélation absolue avec l'étiquette sur
l'apprentissage (instrument indépendant de la mesure par intervention). Clamp à
``-2 * signe(corrélation)`` en unités standardisées, soit une poussée vers la
classe 0. Contrôles : 200 tirages de cibles aléatoires appariées en norme et en
fréquence (``random_target_matched``, tolérance relative 0,5), chacune poussée
dans son propre sens.

Critères fixés avant la lecture des résultats, par banc et sur cinq graines :

1. banc appris : exactitude de test >= 0,80 sur chaque graine, sinon
   ``INCONCLUSIVE`` ;
2. spécificité : rang empirique avec correction +1 (part des contrôles dont la
   chute de marge atteint celle de la cible), ajusté par Holm sur les graines,
   <= 0,05 sur chaque graine. Ce score descriptif n'est pas une p-valeur
   inférentielle : la cible, choisie par corrélation, n'est pas échangeable
   avec les contrôles aléatoires ;
3. contre-factuel : l'échange des features cibles entre échantillons confiants des
   deux classes change plus de prédictions que l'échange des features de
   contrôle (moyenne des tirages), sur chaque graine.

``SUPPORTED`` exige 2 et 3 ; sinon ``NOT_SUPPORTED``.

Portée : un clamp sur l'entrée d'un réseau est bien une intervention sur le
calcul du modèle. Il ne dit rien de la causalité dans le monde : sur données
observationnelles, la corrélation qui désigne la cible peut tenir à un facteur
commun.

Usage : ``python ict22b_axe3_non_jouet.py [--ecrire]`` (CPU).
"""

from __future__ import annotations

import argparse
import dataclasses
import hashlib
import json
import sys
from datetime import datetime, timezone
from pathlib import Path

import numpy as np
import sklearn
import torch
from sklearn.datasets import load_breast_cancer, load_digits
from sklearn.model_selection import train_test_split

SERIE = Path(__file__).resolve().parents[1]
if str(SERIE) not in sys.path:
    sys.path.insert(0, str(SERIE))

from ict.causal_engine import (  # noqa: E402
    InterventionSpec,
    apply_intervention,
    damage_metrics,
    holm_adjust,
    interchange_panels,
    random_target_matched,
    selectivity_verdict,
    symmetric_doses,
)

SORTIE = SERIE / "results" / "ict22b" / "axe3_non_jouet.json"
GRAINES = (0, 1, 7, 42, 99)
BANCS = ("synthetique", "synthetique_cible_bruit", "cancer_sein", "chiffres_3_8")
K_CIBLES = 2
DOSE = 2.0
N_TIRAGES = 200
REL_TOL = 0.5
N_PAIRES = 20
SEUIL_EXACTITUDE = 0.80
ALPHA = 0.05


def banc_synthetique(graine: int) -> dict:
    """Banc du carnet : ``Classe = 1`` ssi ``x3 + 0,8 x17 > 0``, 10 % de bruit."""
    rng = np.random.default_rng(graine)
    n_train, n_test, d = 4000, 200, 32
    x = rng.normal(size=(n_train + n_test, d))
    y_propre = (x[:, 3] + 0.8 * x[:, 17] > 0).astype(np.int64)
    bascule = rng.random(n_train + n_test) < 0.10
    y = np.where(bascule, 1 - y_propre, y_propre)
    return {"x_train": x[:n_train], "y_train": y[:n_train],
            "x_test": x[n_train:], "y_test": y[n_train:]}


def donnees_reelles(nom: str) -> tuple[np.ndarray, np.ndarray]:
    """Jeu réel brut (x, y binaire) livré avec scikit-learn, sans réseau."""
    if nom == "cancer_sein":
        jeu = load_breast_cancer()
        return np.asarray(jeu.data, float), np.asarray(jeu.target, np.int64)
    if nom == "chiffres_3_8":
        jeu = load_digits()
        garder = np.isin(jeu.target, (3, 8))
        return (np.asarray(jeu.data[garder], float),
                (jeu.target[garder] == 8).astype(np.int64))
    raise ValueError(f"jeu inconnu : {nom}")


def banc_reel(nom: str, graine: int) -> dict:
    """Découpage stratifié 70/30, standardisation apprise sur l'apprentissage."""
    x, y = donnees_reelles(nom)
    x_tr, x_te, y_tr, y_te = train_test_split(
        x, y, test_size=0.3, random_state=graine, stratify=y)
    garder = x_tr.std(axis=0) > 0
    x_tr, x_te = x_tr[:, garder], x_te[:, garder]
    moyenne, ecart = x_tr.mean(axis=0), x_tr.std(axis=0)
    return {"x_train": (x_tr - moyenne) / ecart, "y_train": y_tr,
            "x_test": (x_te - moyenne) / ecart, "y_test": y_te}


def entrainer(x: np.ndarray, y: np.ndarray, graine: int) -> torch.nn.Module:
    """MLP du carnet (d -> 32 -> 2), Adam plein lot, décroissance 3e-2."""
    torch.manual_seed(graine)
    modele = torch.nn.Sequential(
        torch.nn.Linear(x.shape[1], 32), torch.nn.ReLU(), torch.nn.Linear(32, 2)
    ).double()
    optimiseur = torch.optim.Adam(modele.parameters(), lr=0.01, weight_decay=3e-2)
    xt, yt = torch.from_numpy(x), torch.from_numpy(y)
    for _ in range(3000):
        optimiseur.zero_grad()
        torch.nn.functional.cross_entropy(modele(xt), yt).backward()
        optimiseur.step()
    modele.eval()
    return modele


def marge(modele: torch.nn.Module, x: np.ndarray) -> np.ndarray:
    """Marge de la classe 1 (logit 1 - logit 0) par échantillon."""
    with torch.no_grad():
        sortie = modele(torch.from_numpy(np.ascontiguousarray(x)))
    return (sortie[:, 1] - sortie[:, 0]).numpy()


def correlations(x: np.ndarray, y: np.ndarray) -> np.ndarray:
    """Corrélation de Pearson de chaque feature avec l'étiquette binaire."""
    xc = x - x.mean(axis=0)
    yc = y - y.mean()
    denominateur = np.sqrt((xc ** 2).sum(axis=0) * (yc ** 2).sum())
    return np.divide(xc.T @ yc, denominateur,
                     out=np.zeros(x.shape[1]), where=denominateur > 0)


def specification(n_lignes: int, features: tuple[int, ...], signes: np.ndarray,
                  graine: int, dose: float = DOSE) -> InterventionSpec:
    """Clamp des ``features`` à ``-dose * signe`` sur toutes les lignes."""
    return InterventionSpec(
        operation="clamp", instrument="synthetic", layer=0,
        positions=tuple(range(n_lignes)), features=features, dose=dose,
        direction=tuple(float(-signes[j]) for j in features),
        run=f"ict22b-axe3-{graine}", seed=graine,
    )


def controles(x_test: np.ndarray, spec: InterventionSpec, signes: np.ndarray,
              normes: np.ndarray, frequences: np.ndarray,
              graine: int) -> list[InterventionSpec]:
    """Tirages de cibles appariées, chacune poussée dans son propre sens."""
    specs = []
    for tirage in range(N_TIRAGES):
        tire = random_target_matched(
            x_test, spec, feature_norms=normes, feature_freqs=frequences,
            rel_tol=REL_TOL, rng=np.random.default_rng([graine, tirage]))
        specs.append(dataclasses.replace(
            tire, direction=tuple(float(-signes[j]) for j in tire.features)))
    return specs


def bascules_par_echange(modele: torch.nn.Module, a: np.ndarray, b: np.ndarray,
                         features: tuple[int, ...]) -> float:
    """Part des prédictions changées par l'échange des features entre a et b."""
    spec = InterventionSpec(
        operation="interchange", instrument="synthetic", layer=0,
        positions=tuple(range(len(a))), features=features,
        run="classe-1", paired_run="classe-0",
    )
    a_apres, b_apres = interchange_panels(a, b, spec)
    changees = ((marge(modele, a_apres) <= 0).sum()
                + (marge(modele, b_apres) > 0).sum())
    return float(changees) / (2 * len(a))


def mesurer_graine(nom: str, graine: int) -> dict:
    """Un banc, une graine : apprentissage, cible, contrôles, mesures."""
    if nom.startswith("synthetique"):
        banc = banc_synthetique(graine)
    else:
        banc = banc_reel(nom, graine)
    x_tr, y_tr, x_te, y_te = (banc[c] for c in ("x_train", "y_train", "x_test", "y_test"))

    modele = entrainer(x_tr, y_tr, graine)
    base = marge(modele, x_te)
    exactitude = float(((base > 0) == y_te).mean())

    r = correlations(x_tr, y_tr)
    signes = np.where(r >= 0, 1.0, -1.0)
    if nom == "synthetique_cible_bruit":
        bruit = [j for j in range(x_tr.shape[1]) if j not in (3, 17)]
        cible = tuple(sorted(int(j) for j in np.random.default_rng(graine).choice(
            bruit, size=K_CIBLES, replace=False)))
    else:
        cible = tuple(sorted(int(j) for j in np.argsort(-np.abs(r))[:K_CIBLES]))

    spec = specification(len(x_te), cible, signes, graine)
    apres = apply_intervention(x_te, spec)
    chute = base - marge(modele, apres)

    normes = x_tr.std(axis=0)
    frequences = (np.abs(x_tr) > 1.0).mean(axis=0)
    tires = controles(x_te, spec, signes, normes, frequences, graine)
    chutes_controles = np.array(
        [float((base - marge(modele, apply_intervention(x_te, c))).mean())
         for c in tires])
    p = float(1 + (chutes_controles >= chute.mean()).sum()) / (len(tires) + 1)

    ordre = np.argsort(base)
    confiants_1 = [i for i in ordre[::-1] if base[i] > 0 and y_te[i] == 1]
    confiants_0 = [i for i in ordre if base[i] <= 0 and y_te[i] == 0]
    n = min(N_PAIRES, len(confiants_1), len(confiants_0))
    a, b = x_te[confiants_1[:n]], x_te[confiants_0[:n]]
    echange_cible = bascules_par_echange(modele, a, b, cible)
    echange_controle = float(np.mean(
        [bascules_par_echange(modele, a, b, c.features) for c in tires]))

    reponse = {}
    for dose in sorted(symmetric_doses(DOSE, 3)):
        sens = signes if dose > 0 else -signes
        s = specification(len(x_te), cible, sens, graine, dose=abs(dose))
        reponse[f"{dose:+.1f}"] = float((base - marge(modele, apply_intervention(x_te, s))).mean())

    dommage = damage_metrics(x_te, apres, spec)
    return {
        "graine": graine,
        "n_features": int(x_tr.shape[1]),
        "n_train": int(len(x_tr)), "n_test": int(len(x_te)),
        "exactitude_test": exactitude,
        "cible": list(cible),
        "correlation_cible": [float(r[j]) for j in cible],
        "exactitude_apres_clamp": float(((marge(modele, apres) > 0) == y_te).mean()),
        "chute_marge_cible": float(chute.mean()),
        "chute_marge_controles_mediane": float(np.median(chutes_controles)),
        "chute_marge_controles_max": float(chutes_controles.max()),
        "p_permutation": p,
        "bascules_echange_cible": echange_cible,
        "bascules_echange_controles": echange_controle,
        "n_paires": int(n),
        "reponse_dose": reponse,
        "selectivite_etat": selectivity_verdict(dommage),
    }


def juger(graines: list[dict]) -> dict:
    """Appliquer les trois critères fixés dans la documentation du module."""
    ajustees = holm_adjust([g["p_permutation"] for g in graines])
    appris = bool(graines) and all(g["exactitude_test"] >= SEUIL_EXACTITUDE for g in graines)
    specifique = bool(graines) and all(p <= ALPHA for p in ajustees)
    contrefactuel = bool(graines) and all(
        g["bascules_echange_cible"] > g["bascules_echange_controles"] for g in graines)
    if not appris:
        verdict = "INCONCLUSIVE"
    elif specifique and contrefactuel:
        verdict = "SUPPORTED"
    else:
        verdict = "NOT_SUPPORTED"
    return {
        "p_holm": [float(p) for p in ajustees],
        "banc_appris": appris,
        "specificite": specifique,
        "contrefactuel": contrefactuel,
        # Diagnostic descriptif : une bascule ne garantit pas la puissance du test.
        "contrefactuel_informatif": bool(graines) and all(
            g["bascules_echange_cible"] > 0 or g["bascules_echange_controles"] > 0
            for g in graines),
        "verdict": verdict,
    }


def experience(bancs: tuple[str, ...] = BANCS,
               graines: tuple[int, ...] = GRAINES) -> dict:
    """Mesurer chaque banc sur chaque graine, puis le juger."""
    fils = torch.get_num_threads()
    torch.set_num_threads(1)
    try:
        resultats = {}
        for nom in bancs:
            mesures = [mesurer_graine(nom, g) for g in graines]
            resultats[nom] = {"graines": mesures, "jugement": juger(mesures)}
            if not nom.startswith("synthetique"):
                x, y = donnees_reelles(nom)
                resultats[nom]["sha256_donnees"] = hashlib.sha256(
                    np.ascontiguousarray(x).tobytes() + y.tobytes()).hexdigest()
    finally:
        torch.set_num_threads(fils)
    return {
        "date_utc": datetime.now(timezone.utc).isoformat(),
        "numpy": np.__version__, "sklearn": sklearn.__version__,
        "torch": torch.__version__.split("+")[0],
        "parametres": {"k_cibles": K_CIBLES, "dose": DOSE, "n_tirages": N_TIRAGES,
                       "rel_tol": REL_TOL, "n_paires": N_PAIRES,
                       "seuil_exactitude": SEUIL_EXACTITUDE, "alpha": ALPHA},
        "limite": "Intervention sur l'entrée du réseau : causale pour le calcul du "
                  "modèle, muette sur la causalité dans le monde.",
        "bancs": resultats,
    }


if __name__ == "__main__":
    analyseur = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    analyseur.add_argument("--ecrire", action="store_true",
                           help=f"écrire {SORTIE.name} dans results/ict22b/")
    arguments = analyseur.parse_args()
    bilan = experience()
    texte = json.dumps(bilan, indent=2, ensure_ascii=False, allow_nan=False) + "\n"
    if arguments.ecrire:
        SORTIE.parent.mkdir(parents=True, exist_ok=True)
        SORTIE.write_text(texte, encoding="utf-8", newline="\n")
    for nom, banc in bilan["bancs"].items():
        jugement = banc["jugement"]
        print(f"{nom:24s} {jugement['verdict']:13s} "
              f"specificite={jugement['specificite']} contrefactuel={jugement['contrefactuel']}")
