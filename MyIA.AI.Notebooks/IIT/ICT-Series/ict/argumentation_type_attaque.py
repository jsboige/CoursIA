"""Terrain 2 (#35130) : le jugement d'un lecteur suit-il le type de l'attaque ?

Deux instruments. **A**, le graphe d'argumentation abstrait (Dung) : deux
dialogues de même graphe lui sont indiscernables. **B**, le type d'attaque au
sens d'ASPIC+ (prémisse, inférence, conclusion) : il prédit qu'une inversion de
préférence relève la thèse pour un type et pas pour l'autre.

Ce module porte ce qui se fixe avant toute lecture :

1. la vérification, paire par paire, que les deux membres ont le même graphe
   et l'état prévu avant et après l'inversion (:func:`verifier`, via Tweety,
   l'organe natif joint par :mod:`ict.tweety_bridge`) ;
2. l'analyse pré-enregistrée des lectures (:func:`analyser`, sans Java).

Chaque paire est lue dans deux bras : le même dialogue avec la phrase qui
inverse la préférence, et le même dialogue avec une phrase neutre de longueur
comparable à la place. Le bras neutre dit ce qui se rétablit sans l'inversion ;
l'écart net des deux bras est ce qui attribue l'écart à l'inversion.

Les constructions à graphe identique viennent de la lane
``myia-ai-01:2025-Epita-Intelligence-Symbolique`` (commentaire 8126568983 de
#35130). Fiche : ``docs/ict/argumentation-type-attaque-pre-enregistrement.md``.
"""

from __future__ import annotations

import math
from dataclasses import dataclass
from typing import Dict, List, Mapping, Optional, Sequence, Tuple

import numpy as np

from .tweety_bridge import ensure_jvm

TYPES = ("inference", "conclusion", "premisse")
#: « argumentee » : l'objectant raisonne (``t => non x``) ;
#: « affirmee » : il affirme seulement ``non x``.
FORMES = ("argumentee", "affirmee")
INVERSIONS = ("aucune", "regles", "premisses", "toutes")
#: (principe de maillon, ordre élitiste) : les quatre variantes vérifiées.
VARIANTES = (
    ("dernier_maillon", True),
    ("dernier_maillon", False),
    ("maillon_faible", True),
    ("maillon_faible", False),
)

# Listes passées au comparateur de Tweety, sans et avec inversion.
_ORDRE_REGLES = {False: ("r1", "r", "s"), True: ("s", "r1", "r")}
_ORDRE_PREMISSES = {False: ("np", "np2", "nt", "nt2"), True: ("nt", "nt2", "np", "np2")}


@dataclass(frozen=True)
class Classe:
    """Une classe de paires : forme de l'objection, types, inversion appliquée."""

    forme: str
    types: Tuple[str, str]
    inversion: str
    principale: bool


CLASSES: Dict[str, Classe] = {
    "inference_conclusion": Classe("argumentee", ("conclusion", "inference"), "toutes", True),
    "inference_premisse": Classe("affirmee", ("premisse", "inference"), "toutes", True),
    "temoin_regles": Classe("affirmee", ("premisse", "inference"), "regles", False),
}

#: Bascule « tombe -> tient » prédite par B quand toutes les préférences
#: s'inversent. Vérifiée contre Tweety par les tests.
BASCULE_PREDITE: Dict[Tuple[str, str], bool] = {
    ("argumentee", "conclusion"): True,
    ("argumentee", "inference"): False,
    ("affirmee", "premisse"): True,
    ("affirmee", "inference"): False,
}


@dataclass(frozen=True)
class Profil:
    """Graphe abstrait (rôles canoniques) et état de la thèse."""

    attaques: Tuple[Tuple[str, str], ...]
    arguments: int
    these: str  # "tient" | "tombe" | "indecis"


# --------------------------------------------------------------------------- #
#  Organe natif : ASPIC+ de Tweety                                            #
# --------------------------------------------------------------------------- #


def _theorie(type_attaque: str, forme: str):
    """Construire la théorie ASPIC+ d'un membre (Tweety)."""
    from org.tweetyproject.arg.aspic.ruleformulagenerator import (  # type: ignore
        PlFormulaGenerator,
    )
    from org.tweetyproject.arg.aspic.syntax import (  # type: ignore
        AspicArgumentationTheory,
        DefeasibleInferenceRule,
    )
    from org.tweetyproject.logics.pl.syntax import Negation, Proposition  # type: ignore

    p, p2, m, t, q = (Proposition(x) for x in ("p", "p2", "m", "t", "q"))
    theorie = AspicArgumentationTheory(PlFormulaGenerator())

    def regle(nom, premisses, conclusion) -> None:
        r = DefeasibleInferenceRule()
        r.setName(nom)
        for premisse in premisses:
            r.addPremise(premisse)
        r.setConclusion(conclusion)
        theorie.addRule(r)

    def premisse_ordinaire(nom, formule) -> None:
        theorie.addOrdinaryPremise(formule)
        nommees = 0
        for r in theorie:  # nommer l'objet prémisse créé par Tweety lui-même
            if r.getPremise().isEmpty() and str(r.getConclusion()) == str(formule):
                r.setName(nom)
                nommees += 1
        assert nommees == 1, f"prémisse {nom} : {nommees} objets"

    premisse_ordinaire("np", p)
    if type_attaque == "premisse":  # p, p2 => q ; p attaquée
        premisse_ordinaire("np2", p2)
        regle("r", [p, p2], q)
        cible = "p"
    else:  # p => m => q ; la règle p -> m (inférence) ou m (conclusion)
        regle("r1", [p], m)
        regle("r", [m], q)
        cible = "r1" if type_attaque == "inference" else "m"
    negation = Negation(Proposition(cible))
    if forme == "argumentee":
        premisse_ordinaire("nt", t)
        regle("s", [t], negation)
    else:  # affirmation nue ; t ajouté pour garder le même nombre d'arguments
        premisse_ordinaire("nt", negation)
        premisse_ordinaire("nt2", t)
    return theorie


def profil(
    type_attaque: str,
    forme: str,
    inversion: str = "aucune",
    variante: Tuple[str, bool] = ("dernier_maillon", True),
) -> Profil:
    """Graphe abstrait et état de la thèse d'un membre, calculés par Tweety."""
    if type_attaque not in TYPES or forme not in FORMES or inversion not in INVERSIONS:
        raise ValueError(f"membre inconnu : {type_attaque}, {forme}, {inversion}")
    maillon, elitiste = variante
    ensure_jvm()
    from java.util import ArrayList  # type: ignore
    from org.tweetyproject.arg.aspic.order import (  # type: ignore
        LastLinkOrder,
        RuleComparator,
        WeakestLinkOrder,
    )
    from org.tweetyproject.arg.dung.reasoner import (  # type: ignore
        SimpleGroundedReasoner,
        SimplePreferredReasoner,
    )

    def liste(elements):
        a = ArrayList()
        for element in elements:
            a.add(element)
        return a

    theorie = _theorie(type_attaque, forme)
    ordre = LastLinkOrder if maillon == "dernier_maillon" else WeakestLinkOrder
    theorie.setOrder(
        ordre(
            RuleComparator(liste(_ORDRE_REGLES[inversion in ("regles", "toutes")])),
            RuleComparator(liste(_ORDRE_PREMISSES[inversion in ("premisses", "toutes")])),
            elitiste,
        )
    )
    dung = theorie.asDungTheory()
    noms = {a: str(a.getTopRule().getName()) for a in theorie.getArguments()}
    noms = {a: noms[a] for a in dung}
    roles = {
        "s" if forme == "argumentee" else "nt": "B",
        "np" if type_attaque == "premisse" else "r1": "x",
        "r": "A",
    }
    attaques = sorted(
        (
            roles.get(noms[att.getAttacker()], noms[att.getAttacker()]),
            roles.get(noms[att.getAttacked()], noms[att.getAttacked()]),
        )
        for att in dung.getAttacks()
    )
    these = [a for a in noms if noms[a] == "r"][0]
    if SimpleGroundedReasoner().getModel(dung).contains(these):
        etat = "tient"
    elif all(not e.contains(these) for e in SimplePreferredReasoner().getModels(dung)):
        etat = "tombe"
    else:
        etat = "indecis"
    return Profil(tuple(attaques), len(noms), etat)


def verifier(nom_classe: str, types: Optional[Tuple[str, str]] = None) -> List[str]:
    """Écarts d'une paire à ce que la fiche affirme ; liste vide si tout tient.

    Vérifie, sous les quatre variantes d'ordre : même graphe et même nombre
    d'arguments avant inversion, thèse tombée des deux côtés, puis état prévu
    après inversion. ``types`` sert aux témoins de même type
    (``nom_classe="temoin_meme_type:<forme>"``).
    """
    if nom_classe.startswith("temoin_meme_type:"):
        forme = nom_classe.split(":", 1)[1]
        if types is None or types[0] != types[1]:
            raise ValueError("un témoin de même type demande deux types égaux")
        classe = Classe(forme, types, "toutes", False)
    else:
        classe = CLASSES[nom_classe]
    ecarts: List[str] = []
    for variante in VARIANTES:
        a, b = (profil(t, classe.forme, "aucune", variante) for t in classe.types)
        nom = f"{nom_classe} {variante[0]} élitiste={variante[1]}"
        if (a.attaques, a.arguments) != (b.attaques, b.arguments):
            ecarts.append(f"{nom} : graphes différents avant inversion")
        if (a.these, b.these) != ("tombe", "tombe"):
            ecarts.append(f"{nom} : avant inversion, thèse {a.these} / {b.these}")
        apres = tuple(
            profil(t, classe.forme, classe.inversion, variante).these for t in classe.types
        )
        if classe.principale:
            attendu: Optional[Tuple[str, str]] = ("tient", "tombe")
        elif nom_classe == "temoin_regles":
            attendu = ("tombe", "tombe")
        else:
            attendu = None
        if attendu is not None and apres != attendu:
            ecarts.append(f"{nom} : après inversion, {apres} au lieu de {attendu}")
        if attendu is None and apres[0] != apres[1]:
            ecarts.append(f"{nom} : témoin qui sépare ses membres, {apres}")
    return ecarts


# --------------------------------------------------------------------------- #
#  Analyse pré-enregistrée des lectures                                       #
# --------------------------------------------------------------------------- #

REPONSES = ("tient", "tombe", "indecis")
MEMBRES = ("a", "b")
#: Deux bras, mêmes dialogues et mêmes tours 1 à 4. Au tour 5, la phrase qui
#: inverse la préférence (``inversion``) ou une phrase neutre de longueur
#: comparable (``neutre``). Le bras neutre dit ce qui se rétablit sans elle.
BRAS = ("inversion", "neutre")
LECTURES_MIN = 8
LECTEURS_MIN = 4
ALPHA_SEUIL = 0.012
PAIRES_MIN = 16
TEMOINS_MIN = 6
#: Lectures « tombe » avant, au moins, dans chacune des quatre cases d'une paire
#: (deux membres, deux bras) pour que son écart net se lise. Une paire en
#: dessous compte comme un échec de l'écart net ; elle n'est jamais retirée.
TOMBE_AVANT_MIN = 3
#: Écart net plus petit que cela : nul. 2/6 - 1/6 et 1/6 sont le même nombre
#: et n'ont pas la même écriture en machine.
EPSILON = 1e-12
#: Lectures par case (dialogue, formulation, bras) retenues au gel du
#: 07/01/2027 : décision du coordinateur du 30/12/2026, sur les mesures de
#: puissance de la section 5 de la fiche. Ce n'est pas un plancher de
#: validité — :data:`LECTURES_MIN` l'est — mais la taille d'échantillon
#: arrêtée avant toute lecture.
LECTURES_PLAN = 16


def seuil(n: int, alpha: float = ALPHA_SEUIL) -> Optional[int]:
    """Plus petit ``k`` tel que P(Binomiale(n, 1/2) >= k) <= ``alpha``."""
    cumul = 0
    meilleur = None
    for k in range(n, -1, -1):
        cumul += math.comb(n, k)
        if cumul / 2**n > alpha:
            break
        meilleur = k
    return meilleur


def _bascules(lectures: Sequence[Mapping[str, str]]) -> np.ndarray:
    return np.array(
        [l["avant"] == "tombe" and l["apres"] == "tient" for l in lectures], dtype=float
    )


def _grouper(lectures: Sequence[Mapping[str, str]]) -> Dict[tuple, list]:
    groupes: Dict[tuple, list] = {}
    for ligne in lectures:
        if ligne["avant"] not in REPONSES or ligne["apres"] not in REPONSES:
            raise ValueError(f"réponse hors des trois permises : {ligne}")
        if ligne.get("bras") not in BRAS:
            raise ValueError(f"bras absent ou hors des deux permis ({' / '.join(BRAS)}) : {ligne}")
        cle = (ligne["paire"], ligne["membre"], ligne["formulation"], ligne["bras"])
        groupes.setdefault(cle, []).append(ligne)
    return groupes


def _p95_bruit(
    paires: Sequence[Tuple[np.ndarray, np.ndarray]], n: int, graine: int
) -> float:
    """95e centile de l'écart moyen quand les deux membres sont échangeables."""
    rng = np.random.default_rng(graine)
    moyennes = np.zeros(n)
    for a, b in paires:
        ensemble = np.concatenate([a, b])
        tirages = rng.permuted(np.tile(ensemble, (n, 1)), axis=1)
        moyennes += np.abs(tirages[:, : a.size].mean(axis=1) - tirages[:, a.size :].mean(axis=1))
    return float(np.quantile(moyennes / len(paires), 0.95))


def analyser(
    lectures: Sequence[Mapping[str, str]],
    cas: Sequence[Mapping[str, object]],
    mots_seuls: Mapping[str, str],
    *,
    n_reechantillons: int = 10_000,
    graine: int = 35130,
) -> Dict[str, object]:
    """Appliquer l'arbre de décision de la fiche aux lectures.

    ``lectures`` : lignes ``paire, membre (a|b), formulation, bras, lecteur,
    avant, apres`` ; ``bras`` vaut ``inversion`` ou ``neutre`` (voir
    :data:`BRAS`). Le bras neutre est exigé des seules paires principales :
    lui seul entre dans l'écart net. ``cas`` : les paires retenues,
    ``{"paire", "classe", "types": {"a", "b"}}`` ; la classe d'un témoin de
    même type est ``temoin_meme_type:<forme>``. ``mots_seuls`` : pour chaque
    paire principale, le membre que le témoin « mots seuls » donne comme
    basculant, ou ``"egal"`` quand il ne départage pas (compté dans aucun des
    deux sens).

    Trois comptes par formulation, tous sur les paires principales :

    - ``B`` : paires dont le membre prédit bascule plus souvent que l'autre.
      C'est le compte publié, et le résultat principal ;
    - ``B_conditionnel`` : même comparaison parmi les seules lectures « tombe »
      avant. Rapporté, sans peser sur le verdict ;
    - ``B_net`` : cette part sous l'inversion moins la même part sous phrase
      neutre. Une paire dont une case a moins de :data:`TOMBE_AVANT_MIN`
      lectures « tombe » compte comme un échec et figure dans
      ``paires_peu_de_tombe`` ; elle n'est jamais retirée.

    Le témoin « mots seuls » est compté sur **les deux échelles** :
    ``mots_seuls_brut`` sur l'écart brut (le compte publié) et
    ``mots_seuls_net`` sur l'écart net, la grandeur du verdict. Seul le
    compte net décide : un témoin qui explique autant de paires que le
    verdict, sur la même échelle, réfute.

    Le verdict positif exige ``B`` **et** ``B_net`` au seuil : ``B`` monte aussi
    quand un membre tombait plus souvent avant l'inversion, ou quand la thèse
    se rétablit sans elle.
    """
    groupes = _grouper(lectures)
    formulations = sorted({cle[2] for cle in groupes})
    if len(formulations) != 2:
        raise ValueError(f"deux formulations attendues, reçu {formulations}")
    principales = [p for p in cas if str(p["classe"]) in CLASSES and CLASSES[str(p["classe"])].principale]
    temoins = [p for p in cas if p not in principales]
    lectures_min = None
    for paire in cas:
        # Le bras neutre ne sert qu'aux paires principales : lui seul entre
        # dans l'écart net. Les témoins sont lus dans le bras d'inversion.
        bras_lus = BRAS if paire in principales else BRAS[:1]
        for membre in MEMBRES:
            for formulation in formulations:
                for bras in bras_lus:
                    lus = groupes.get((paire["paire"], membre, formulation, bras), [])
                    lecteurs = {l["lecteur"] for l in lus}
                    if len(lus) < LECTURES_MIN or len(lecteurs) < LECTEURS_MIN:
                        raise ValueError(
                            f"{paire['paire']}/{membre}/{formulation}/{bras} : {len(lus)} lectures de "
                            f"{len(lecteurs)} lecteurs, {LECTURES_MIN} de {LECTEURS_MIN} au moins"
                        )
                    if lectures_min is None or len(lus) < lectures_min:
                        lectures_min = len(lus)

    def taux(identifiant: str, membre: str, formulation: str) -> float:
        return float(_bascules(groupes[(identifiant, membre, formulation, "inversion")]).mean())

    def cellule(identifiant: str, membre: str, formulation: str, bras: str) -> Tuple[int, int]:
        """(lectures « tombe » avant, bascules) d'une case."""
        lus = [l for l in groupes[(identifiant, membre, formulation, bras)] if l["avant"] == "tombe"]
        return len(lus), int(_bascules(lus).sum())

    def taux_conditionnel(identifiant: str, membre: str, formulation: str) -> float:
        tombees, bascules = cellule(identifiant, membre, formulation, "inversion")
        return bascules / tombees if tombees else float("nan")

    def ecart_net(identifiant: str, membre: str, formulation: str) -> Tuple[bool, float]:
        """(lisible, part de « tient » après sous inversion moins sous phrase neutre).

        La part se lit parmi les lectures « tombe » avant, dans chaque bras.
        """
        (n_inv, b_inv), (n_neu, b_neu) = (
            cellule(identifiant, membre, formulation, bras) for bras in BRAS
        )
        if min(n_inv, n_neu) < TOMBE_AVANT_MIN:
            return False, float("nan")
        return True, b_inv / n_inv - b_neu / n_neu

    predit: Dict[str, str] = {}
    for p in principales:
        forme = CLASSES[str(p["classe"])].forme
        bascules = [m for m in MEMBRES if BASCULE_PREDITE[(forme, p["types"][m])]]  # type: ignore[index]
        if len(bascules) != 1:
            raise ValueError(f"{p['paire']} : un seul membre doit basculer, types {p['types']}")
        predit[str(p["paire"])] = bascules[0]

    detail: Dict[str, object] = {}
    par_formulation: Dict[str, Dict[str, int]] = {}
    peu_de_tombe: Dict[str, List[str]] = {}
    for formulation in formulations:
        correct_b = correct_cond = correct_net = 0
        correct_mots = correct_inverse = 0
        correct_mots_net = correct_inverse_net = 0
        peu: List[str] = []
        for identifiant, membre in predit.items():
            autre = "b" if membre == "a" else "a"
            ecart = taux(identifiant, membre, formulation) - taux(identifiant, autre, formulation)
            correct_b += ecart > 0
            correct_cond += taux_conditionnel(identifiant, membre, formulation) > (
                taux_conditionnel(identifiant, autre, formulation)
            )
            lisible_p, net_p = ecart_net(identifiant, membre, formulation)
            lisible_o, net_o = ecart_net(identifiant, autre, formulation)
            ecart_net_paire = net_p - net_o
            if not (lisible_p and lisible_o):
                # Sous le plancher de lectures « tombe » : la paire compte comme
                # un échec de l'écart net, elle n'est pas retirée.
                peu.append(identifiant)
            correct_net += ecart_net_paire > EPSILON
            choisi = mots_seuls[identifiant]
            if choisi not in (*MEMBRES, "egal"):
                raise ValueError(f"mots seuls, {identifiant} : {choisi!r}")
            if choisi != "egal":
                ecart_mots = ecart if choisi == membre else -ecart
                correct_mots += ecart_mots > 0
                correct_inverse += ecart_mots < 0
                # Sur l'écart net, une paire illisible ne compte dans aucun
                # des deux sens : son écart net n'est pas défini.
                net_mots = (
                    ecart_net_paire if choisi == membre else -ecart_net_paire
                )
                correct_mots_net += net_mots > EPSILON
                correct_inverse_net += net_mots < -EPSILON
            detail.setdefault(identifiant, {})[formulation] = {  # type: ignore[union-attr]
                "predit": membre,
                "taux_predit": taux(identifiant, membre, formulation),
                "taux_autre": taux(identifiant, autre, formulation),
                "ecart_brut": ecart,
                "net_predit": net_p,
                "net_autre": net_o,
                "ecart_net": ecart_net_paire,
                "peu_de_tombe": not (lisible_p and lisible_o),
            }
        par_formulation[formulation] = {
            "B": int(correct_b),
            "B_conditionnel": int(correct_cond),
            "B_net": int(correct_net),
            # Le témoin « mots seuls », sur les deux échelles : l'écart brut
            # (le compte publié) et l'écart net (la grandeur du verdict). Le
            # sens le plus favorable au témoin est retenu dans les deux cas :
            # il n'est pas pré-orienté.
            "mots_seuls_brut": int(max(correct_mots, correct_inverse)),
            "mots_seuls_net": int(max(correct_mots_net, correct_inverse_net)),
            "graphe_nu": 0,
        }
        peu_de_tombe[formulation] = sorted(peu)

    tombe_avant: List[float] = []
    signalees: List[str] = []
    for identifiant in predit:
        par_membre = []
        for membre in MEMBRES:
            lignes = [
                l
                for f in formulations
                for l in groupes[(identifiant, membre, f, "inversion")]
            ]
            par_membre.append(sum(l["avant"] == "tombe" for l in lignes) / len(lignes))
        tombe_avant.extend(par_membre)
        if abs(par_membre[0] - par_membre[1]) >= 0.25:
            signalees.append(identifiant)

    paires_temoins = [
        (
            _bascules(groupes[(str(p["paire"]), "a", f, "inversion")]),
            _bascules(groupes[(str(p["paire"]), "b", f, "inversion")]),
        )
        for p in temoins
        for f in formulations
    ]
    bruit: Dict[str, object] = {"paires": len(temoins), "ok": False}
    if len(temoins) >= TEMOINS_MIN:
        ecart_moyen = float(np.mean([abs(a.mean() - b.mean()) for a, b in paires_temoins]))
        p95 = _p95_bruit(paires_temoins, n_reechantillons, graine)
        bruit.update(ecart_moyen=ecart_moyen, p95_bruit=p95, ok=ecart_moyen <= p95 + 1e-12)

    n = len(principales)
    k = seuil(n)
    mediane = float(np.median(tombe_avant)) if tombe_avant else 0.0
    if n < PAIRES_MIN or k is None:
        verdict, raison = "NON_CONCLUANT", f"{n} paires principales, {PAIRES_MIN} au moins"
    elif len(temoins) < TEMOINS_MIN:
        # Sous un plancher, le verdict n'est jamais négatif : ce test précède la réfutation.
        verdict, raison = "NON_CONCLUANT", f"{len(temoins)} témoins, {TEMOINS_MIN} au moins"
    elif mediane < 0.5:
        verdict, raison = "NON_CONCLUANT", "la thèse ne tombe pas avant l'inversion"
    elif any(v["B"] < k for v in par_formulation.values()):
        verdict, raison = "REFUTE", "B sous le seuil"
    elif not bruit["ok"]:
        verdict, raison = "NON_CONCLUANT", "les témoins bougent au-delà du bruit de lecture"
    elif any(v["B_net"] < k for v in par_formulation.values()):
        details = ", ".join(
            f"{f} {v['B_net']}/{n}" for f, v in sorted(par_formulation.items()) if v["B_net"] < k
        )
        verdict, raison = "ECART_SANS_L_INVERSION", (
            f"l'écart net du bras sans inversion est sous le seuil ({details}) : "
            "l'écart entre les membres ne vient pas de l'inversion"
        )
    elif any(
        v["B_net"] <= v["mots_seuls_net"] for v in par_formulation.values()
    ):
        # Le témoin se compte sur l'échelle du verdict. Ce test vient après
        # l'écart net : quand l'écart net est nul, la comparaison serait
        # vide (0 contre 0) et masquerait le motif réel.
        verdict, raison = "REFUTE", (
            "pas strictement plus de paires que les mots seuls, sur l'écart net"
        )
    else:
        verdict, raison = (
            "SUIT_LE_TYPE",
            "B et son écart net au seuil sous les deux formulations",
        )
    return {
        "n_principales": n,
        "seuil": k,
        "par_formulation": par_formulation,
        "mediane_tombe_avant": mediane,
        "temoins": bruit,
        "paires_signalees": sorted(signalees),
        "paires_peu_de_tombe": peu_de_tombe,
        "detail": detail,
        "plan": {
            "lectures_par_case": LECTURES_PLAN,
            "lectures_min_observees": lectures_min,
            "plan_atteint": bool(lectures_min is not None and lectures_min >= LECTURES_PLAN),
        },
        "verdict": verdict,
        "raison": raison,
    }
