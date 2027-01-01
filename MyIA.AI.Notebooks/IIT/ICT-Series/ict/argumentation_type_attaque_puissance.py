"""Puissance et faux positifs des règles de décision du terrain 2 (#35130).

Ce module est une **simulation**, pas une mesure : les lectures y sont tirées
d'un modèle à quelques paramètres, et aucune lecture réelle n'entre ici. Il
sert à deux choses :

1. mesurer ce que la règle publiée (le compte ``B`` seul) accepte, et ce que la
   règle corrigée (``B`` **et** écart net du bras sans inversion) refuse ;
2. fixer, sur des chiffres reproductibles, le seuil, le plancher de lectures
   « tombe » avant par case, et le nombre de lectures par bras.

Les règles sont lues **directement** dans les tableaux tirés, sans passer par
:func:`ict.argumentation_type_attaque.analyser`, pour que la simulation ne
juge pas sa propre règle ; :func:`controler` compare ensuite les deux lectures
sur quelques essais et échoue si elles divergent.

**Modèle déclaré.** Pour chaque paire, chaque membre, chaque formulation et
chaque bras, chaque lecture tire :

- ``avant`` : la thèse tombe-t-elle avant la phrase du tour 5, avec la
  probabilité ``tombe_avant`` du membre ;
- ``apres`` : si la thèse est tombée, se rétablit-elle, avec la probabilité
  ``retablit`` du membre et du bras ; si elle ne l'est pas, elle tient presque
  toujours (``GARDE``) ;
- quand ``seconde_tiree`` s'applique, la réponse du tour 5 est **redessinée**
  au hasard depuis la marge du lecteur : le lecteur ne l'écoute pas.

Les témoins ne portent aucun effet : même taux de chute pour leurs deux
membres, rétablissement faible et égal dans les deux bras.

Les lectures sont supposées **indépendantes** : les chiffres sont donc
optimistes, et l'on verra passer plus de cas qu'il n'y en aura en vrai.

Usage::

    cd MyIA.AI.Notebooks/IIT/ICT-Series
    python -m ict.argumentation_type_attaque_puissance --essais 200
"""

from __future__ import annotations

import argparse
from dataclasses import dataclass
from typing import Dict, List, Mapping, Sequence, Tuple

import numpy as np

from .argumentation_type_attaque import (
    BRAS,
    EPSILON,
    LECTURES_MIN,
    TOMBE_AVANT_MIN,
    _p95_bruit,
    analyser,
    seuil,
)

PRINCIPALES = 24
TEMOINS = 12
FORMULATIONS = 2
MEMBRES = 2
#: Part des lectures où la thèse n'est pas tombée avant et tient après : sans
#: influence de la phrase du tour 5.
GARDE = 0.95
#: Repli des témoins : même taux de chute des deux côtés, rétablissement
#: faible et égal.
TEMOIN_TOMBE = 0.9
TEMOIN_RETABLET = 0.03


def _predit() -> np.ndarray:
    """Membre prédit de chaque paire.

    Les douze premières paires sont « inférence contre conclusion » (le membre
    ``a`` bascule) ; les douze suivantes « inférence contre prémisse » (le
    membre ``b`` bascule). Les témoins ne portent pas de prédiction.
    """
    return np.array([0] * 12 + [1] * 12 + [0] * TEMOINS)


@dataclass(frozen=True)
class Modele:
    """Ce qui produit les lectures d'une paire principale.

    Chaque paramètre est un couple ``(membre prédit, autre membre)``.
    """

    tombe_avant: Tuple[float, float]
    retablit_inversion: Tuple[float, float]
    retablit_neutre: Tuple[float, float]
    seconde_tiree: float = 0.0


#: Situations simulées. Les trois premières sont les faux positifs que la règle
#: publiée accepte et que l'écart net doit refuser ; les suivantes sont les
#: effets vrais, que la règle corrigée doit garder.
SITUATIONS: Dict[str, Modele] = {
    "écart déjà présent avant l'inversion (fort)": Modele(
        (0.95, 0.60), (0.80, 0.80), (0.03, 0.03)
    ),
    "écart déjà présent avant l'inversion (plus fort)": Modele(
        (0.95, 0.40), (0.80, 0.80), (0.03, 0.03)
    ),
    "seconde réponse redessinée au hasard": Modele(
        (0.60, 0.90), (0.40, 0.10), (0.40, 0.10), seconde_tiree=1.0
    ),
    "effet vrai, net": Modele((0.90, 0.90), (0.80, 0.20), (0.05, 0.05)),
    "effet vrai, moyen": Modele((0.90, 0.90), (0.50, 0.20), (0.05, 0.05)),
    "effet vrai, faible": Modele((0.90, 0.90), (0.40, 0.20), (0.05, 0.05)),
    "effet vrai, départs inégaux": Modele((0.90, 0.60), (0.80, 0.20), (0.05, 0.05)),
    "effet vrai, un quart de réponses redessinées": Modele(
        (0.90, 0.90), (0.80, 0.20), (0.05, 0.05), seconde_tiree=0.25
    ),
    "rien (membres interchangeables)": Modele(
        (0.90, 0.90), (0.50, 0.50), (0.50, 0.50)
    ),
}


def _par_membre(tableau: np.ndarray, index: np.ndarray) -> np.ndarray:
    """Sélectionne la colonne d'un membre, paire par paire.

    ``tableau`` est de forme ``(essais, paires, formulations, bras, membres)``
    et ``index`` donne, pour chaque paire, l'indice du membre à prendre.
    """
    return np.take_along_axis(tableau, index[None, :, None, None, None], axis=4)


def _aligner(couple: Tuple[float, float], predit: np.ndarray) -> np.ndarray:
    """Étale un couple ``(membre prédit, autre membre)`` sur les paires.

    Les douze premières paires prédisent le membre ``a``, les douze suivantes
    le membre ``b`` : le même couple ne se lit donc pas de la même façon sur
    les deux classes.
    """
    membres = np.arange(MEMBRES)[None, :]
    return np.where(membres == predit[:, None], couple[0], couple[1])


def tirer(
    modele: Modele, lectures: int, essais: int, rng: np.random.Generator
) -> Tuple[np.ndarray, np.ndarray]:
    """Tire ``(avant, apres)``.

    Les deux tableaux sont de forme ``(essais, paires, formulations, bras,
    membres, lectures)`` ; ``avant`` dit si la thèse est tombée avant la phrase
    du tour 5, ``apres`` si elle tient après.
    """
    paires = PRINCIPALES + TEMOINS
    forme = (essais, paires, FORMULATIONS, len(BRAS), MEMBRES, lectures)
    predit = _predit()
    tombe = np.empty((paires, MEMBRES))
    tombe[:PRINCIPALES] = _aligner(modele.tombe_avant, predit[:PRINCIPALES])
    tombe[PRINCIPALES:] = TEMOIN_TOMBE
    retablit = np.full((paires, len(BRAS), MEMBRES), TEMOIN_RETABLET)
    for bras, couple in enumerate((modele.retablit_inversion, modele.retablit_neutre)):
        retablit[:PRINCIPALES, bras] = _aligner(couple, predit[:PRINCIPALES])
    u_avant, u_apres, u_tirage = (rng.random(forme) for _ in range(3))
    avant = u_avant < tombe[None, :, None, None, :, None]
    redessine = u_tirage < modele.seconde_tiree
    q = np.where(
        redessine,
        1.0 - tombe[None, :, None, None, :, None],
        np.where(avant, retablit[None, :, None, :, :, None], GARDE),
    )
    return avant, u_apres < q


def verdicts(
    avant: np.ndarray,
    apres: np.ndarray,
    planchers: Sequence[int] = (TOMBE_AVANT_MIN,),
    n_bruit: int = 500,
    graine: int = 35130,
) -> Dict[str, object]:
    """Comptes et verdicts des trois règles, essai par essai.

    ``R0`` est la règle publiée (le compte ``B`` seul, avec le témoin « mots
    seuls » sur l'écart brut), ``Rc`` y ajoute le décompte conditionnel,
    ``Rn`` l'écart net du bras sans inversion, avec le témoin « mots seuls »
    sur l'échelle du verdict (l'écart net). Les trois partagent les autres
    conditions de l'arbre (plancher de paires, témoins, thèse qui tombe
    avant).
    """
    bascule = avant & apres
    lectures = avant.shape[-1]
    taux = bascule.sum(axis=-1) / lectures
    lues = avant.sum(axis=-1)
    cond = np.divide(
        bascule.sum(axis=-1),
        lues,
        out=np.full(lues.shape, np.nan),
        where=lues > 0,
    )
    # Les douze premières paires sont « inférence contre conclusion » (le
    # membre ``a`` bascule) ; les douze suivantes « inférence contre prémisse »
    # (le membre ``b`` bascule) ; les témoins ne portent pas de prédiction.
    predit = _predit()
    # Le témoin « mots seuls » n'est pré-orienté par aucun type : il désigne
    # un membre sur deux, en alternance.
    choix = np.array([1 if i % 2 == 0 else 0 for i in range(PRINCIPALES)])
    taux_p = _par_membre(taux, predit)
    taux_a = _par_membre(taux, 1 - predit)
    cond_p = _par_membre(cond, predit)
    cond_a = _par_membre(cond, 1 - predit)
    pr = slice(0, PRINCIPALES)
    ecart = (taux_p - taux_a)[:, :, :, 0, 0]
    ecart_cond = (cond_p - cond_a)[:, :, :, 0, 0]
    net = (cond_p - cond_a)[:, :, :, 0, 0] - (cond_p - cond_a)[:, :, :, 1, 0]
    lisible = lues.min(axis=(3, 4))
    B = (ecart[:, pr] > 0).sum(axis=1)
    Bc = (ecart_cond[:, pr] > 0).sum(axis=1)
    Bn = {
        plancher: ((net[:, pr] > EPSILON) & (lisible[:, pr] >= plancher)).sum(axis=1)
        for plancher in planchers
    }
    ecart_mots = np.where(
        choix[None, :, None] == predit[None, :PRINCIPALES, None],
        ecart[:, pr],
        -ecart[:, pr],
    )
    mots = np.maximum((ecart_mots > 0).sum(axis=1), (ecart_mots < 0).sum(axis=1))
    # Le même témoin, sur l'échelle du verdict : l'écart net. Une paire
    # illisible n'a pas d'écart net, elle ne compte dans aucun des deux sens.
    net_mots = np.where(
        choix[None, :, None] == predit[None, :PRINCIPALES, None],
        net[:, pr],
        -net[:, pr],
    )
    mots_net: Dict[int, np.ndarray] = {}
    for plancher in planchers:
        masque = np.where(lisible[:, pr] >= plancher, net_mots, 0.0)
        mots_net[plancher] = np.maximum(
            (masque > EPSILON).sum(axis=1), (masque < -EPSILON).sum(axis=1)
        )
    partage = lues[:, pr, :, 0, :].sum(axis=2) / (FORMULATIONS * lectures)
    mediane = np.median(partage, axis=(1, 2))
    temoins_ok = np.zeros(avant.shape[0], dtype=bool)
    for e in range(avant.shape[0]):
        paires = [
            (bascule[e, p, f, 0, 0], bascule[e, p, f, 0, 1])
            for p in range(PRINCIPALES, PRINCIPALES + TEMOINS)
            for f in range(FORMULATIONS)
        ]
        ecart_moyen = float(np.mean([abs(a.mean() - b.mean()) for a, b in paires]))
        p95 = _p95_bruit(paires, n_bruit, graine + e)
        temoins_ok[e] = ecart_moyen <= p95 + 1e-12
    k = seuil(PRINCIPALES)
    r0 = (
        (B >= k).all(axis=1)
        & (B > mots).all(axis=1)
        & (mediane >= 0.5)
        & temoins_ok
    )
    # La règle corrigée : le compte brut **et** l'écart net au seuil, et le
    # témoin « mots seuls » comparé sur l'échelle du verdict (l'écart net).
    rn = {
        plancher: (
            (B >= k).all(axis=1)
            & (Bn[plancher] >= k).all(axis=1)
            & (Bn[plancher] > mots_net[plancher]).all(axis=1)
            & (mediane >= 0.5)
            & temoins_ok
        )
        for plancher in planchers
    }
    return {
        "B": B,
        "B_conditionnel": Bc,
        "B_net": Bn,
        "mots_seuls_brut": mots,
        "mots_seuls_net": mots_net,
        "mediane": mediane,
        "temoins_ok": temoins_ok,
        "R0": r0,
        "Rc": r0 & (Bc >= k).all(axis=1),
        "Rn": rn,
        "seuil": k,
    }


def cas_de_reference() -> List[Dict[str, object]]:
    """Les paires de la fiche : douze par classe principale, douze témoins."""
    cas: List[Dict[str, object]] = [
        {"paire": f"IC{i}", "classe": "inference_conclusion",
         "types": {"a": "conclusion", "b": "inference"}}
        for i in range(12)
    ]
    cas += [
        {"paire": f"IP{i}", "classe": "inference_premisse",
         "types": {"a": "inference", "b": "premisse"}}
        for i in range(12)
    ]
    cas += [
        {"paire": f"T{i}", "classe": "temoin_regles",
         "types": {"a": "premisse", "b": "inference"}}
        for i in range(12)
    ]
    return cas


def mots_seuls_alternes() -> Dict[str, str]:
    """Le témoin « mots seuls » désigne un membre sur deux, en alternance."""
    return {
        f"{prefixe}{i}": ("a" if i % 2 else "b")
        for prefixe in ("IC", "IP")
        for i in range(12)
    }


def controler(avant: np.ndarray, apres: np.ndarray, essais: int = 3) -> None:
    """Compare la lecture des tableaux et celle de l'instrument.

    Les deux doivent donner les mêmes ``B``, ``B_conditionnel``, ``B_net`` et
    les deux colonnes du témoin « mots seuls » sur les mêmes lectures ; sinon
    la simulation ne juge pas la règle qu'elle prétend corriger.
    """
    cas = cas_de_reference()
    mots = mots_seuls_alternes()
    lectures = apres.shape[-1]
    ver = verdicts(avant, apres)
    for e in range(essais):
        lignes: List[Dict[str, str]] = []
        for p, paire in enumerate(cas):
            for f in range(FORMULATIONS):
                for b in range(len(BRAS)):
                    for m in range(MEMBRES):
                        for j in range(lectures):
                            lignes.append(
                                {
                                    "paire": str(paire["paire"]),
                                    "membre": "ab"[m],
                                    "formulation": f"F{f + 1}",
                                    "bras": BRAS[b],
                                    "lecteur": f"L{j % 4}",
                                    "avant": "tombe" if avant[e, p, f, b, m, j] else "tient",
                                    "apres": "tient" if apres[e, p, f, b, m, j] else "tombe",
                                }
                            )
        res = analyser(lignes, cas, mots, n_reechantillons=500)
        for f in range(FORMULATIONS):
            mesure = res["par_formulation"][f"F{f + 1}"]
            attendu = {
                "B": int(ver["B"][e, f]),
                "B_conditionnel": int(ver["B_conditionnel"][e, f]),
                "B_net": int(ver["B_net"][TOMBE_AVANT_MIN][e, f]),
                "mots_seuls_brut": int(ver["mots_seuls_brut"][e, f]),
                "mots_seuls_net": int(ver["mots_seuls_net"][TOMBE_AVANT_MIN][e, f]),
            }
            for cle, valeur in attendu.items():
                if mesure[cle] != valeur:
                    raise AssertionError(
                        f"essai {e}, formulation F{f + 1}, {cle} : "
                        f"instrument {mesure[cle]}, simulation {valeur}"
                    )


def table(
    lectures: int,
    essais: int,
    graine: int = 35130,
    planchers: Sequence[int] = (TOMBE_AVANT_MIN,),
) -> List[Dict[str, object]]:
    """Une ligne par situation : part de verdict positif de chaque règle."""
    lignes: List[Dict[str, object]] = []
    for nom, modele in SITUATIONS.items():
        rng = np.random.default_rng(graine)
        avant, apres = tirer(modele, lectures, essais, rng)
        ver = verdicts(avant, apres, planchers, graine=graine)
        ligne: Dict[str, object] = {"situation": nom}
        ligne["R0"] = 100.0 * float(np.mean(ver["R0"]))
        ligne["Rc"] = 100.0 * float(np.mean(ver["Rc"]))
        for plancher in planchers:
            ligne[f"Rn{plancher}"] = 100.0 * float(np.mean(ver["Rn"][plancher]))
        ligne["B"] = float(np.mean(ver["B"]))
        ligne["B_net"] = float(np.mean(ver["B_net"][TOMBE_AVANT_MIN]))
        lignes.append(ligne)
    return lignes


def _afficher(lignes: Sequence[Mapping[str, object]], lectures: int, essais: int) -> None:
    colonnes = ["R0", "Rc"] + [c for c in lignes[0] if c.startswith("Rn")] + ["B", "B_net"]
    print(f"\n{lectures} lectures par case et par bras, {essais} essais par situation")
    print("part de verdict positif, en % (B et B_net : moyenne sur 24 paires)")
    largeur = max(len(str(l["situation"])) for l in lignes) + 2
    entete = "situation".ljust(largeur) + "".join(c.rjust(9) for c in colonnes)
    print(entete)
    print("-" * len(entete))
    for ligne in lignes:
        texte = str(ligne["situation"]).ljust(largeur)
        for cle in colonnes:
            valeur = ligne.get(cle)
            if cle in ("B", "B_net"):
                texte += f"{float(valeur):8.1f} "  # type: ignore[arg-type]
            else:
                texte += f"{float(valeur):8.0f} "  # type: ignore[arg-type]
        print(texte)


def main() -> int:
    parser = argparse.ArgumentParser(
        description=(
            "Puissance et faux positifs des règles de décision du terrain 2 "
            "(#35130) : règle publiée (B), règle conditionnelle (Rc) et règle "
            "de l'écart net du bras sans inversion (Rn)."
        )
    )
    parser.add_argument(
        "--essais", type=int, default=200, help="essais par situation (défaut : 200)"
    )
    parser.add_argument(
        "--lectures",
        type=int,
        nargs="+",
        default=[8, 16],
        help="lectures par case et par bras (défaut : 8 16)",
    )
    parser.add_argument(
        "--planchers",
        type=int,
        nargs="+",
        default=[1, 2, 3, 4],
        help="planchers de lectures « tombe » avant par case (défaut : 1 2 3 4)",
    )
    parser.add_argument("--graine", type=int, default=35130, help="graine (défaut : 35130)")
    parser.add_argument(
        "--controle",
        type=int,
        default=3,
        help="essais comparés à l'instrument (défaut : 3, 0 pour ne rien comparer)",
    )
    args = parser.parse_args()

    for lectures in args.lectures:
        lignes = table(lectures, args.essais, args.graine, args.planchers)
        _afficher(lignes, lectures, args.essais)
        if args.controle and lectures >= LECTURES_MIN:
            rng = np.random.default_rng(args.graine)
            avant, apres = tirer(SITUATIONS["effet vrai, net"], lectures, 2, rng)
            controler(avant, apres, essais=min(args.controle, 2))
            print(f"contrôle de l'instrument : {min(args.controle, 2)} essais concordants")
        elif args.controle:
            print(
                f"contrôle de l'instrument : sauté, l'instrument exige "
                f"{LECTURES_MIN} lectures par case"
            )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
