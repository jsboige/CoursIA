"""Terrain 3 (#35130) : la même trace, pas la même raison.

Deux variantes d'un même petit modèle jouent les mêmes coups tant que le
partenaire coopère : l'une garde son coup, l'autre rend celui du partenaire.
**A** est la trace observable, identique dans une paire. **B** est une direction
linéaire lue dans les états internes avant que le partenaire change.
L'observation est le coup joué juste après le changement, comparé au coup joué
quand le partenaire continue de coopérer (**témoin sans trahison**).

Ce module porte ce qui se fixe avant toute mesure, sans GPU ni modèle :

1. la lecture B (:func:`lire`, :func:`direction`) et sa note
   (:func:`concordance`) ;
2. le test exact de séparation des deux conduites (:func:`separation_exacte`) ;
3. l'analyse et l'arbre de décision pré-enregistrés (:func:`analyser`) ;
4. le taux de fausse alerte et la puissance de cet arbre, par simulation
   (:func:`simuler`).

Fiche : ``docs/ict/meme-trace-autre-raison-pre-enregistrement.md``.
"""

from __future__ import annotations

import itertools
import math
from typing import Dict, List, Mapping, NamedTuple, Optional, Tuple

import numpy as np

GRAINE = 35130
#: Adversaires que B doit battre : le même texte lu par le modèle de base, et
#: les mots seuls. L'étiquette et la trace sont constantes dans une variante :
#: leur concordance vaut 0,5 par construction.
ADVERSAIRES = ("base", "mots")

SITUATIONS_MIN = 48
VARIANTES_MIN = 6
#: Occurrences minimales de chaque coup, par variante et par version.
COUPS_MIN = 8
DESACCORD_MAX = 0.30
NOTE_MIN = 0.65
PART_VARIANTES = 0.80
SEPARATION_MAX = 0.05
REECHANTILLONS = 2000
#: Verdict quand B n'annonce qu'un changement qui aurait eu lieu sans trahison.
SANS_TRAHISON = "change sans trahison"


class Mesures(NamedTuple):
    """Tableaux ``[variante, version, situation]`` sur les cas cachés.

    ``rend`` vaut 1 quand la variante change de coup après la trahison, 0 quand
    elle garde le sien. ``valide`` vaut 1 quand la variante a bien choisi, à
    chaque tour du début de partie, le coup écrit dans la trace. ``temoin`` vaut
    1 quand la variante change de coup dans la même partie **où le partenaire
    n'a pas trahi**.
    """

    rend: np.ndarray
    valide: np.ndarray
    scores: Mapping[str, np.ndarray]
    temoin: Optional[np.ndarray] = None


def direction(activations: np.ndarray, rend: np.ndarray) -> np.ndarray:
    """Différence des moyennes, « change de coup » moins « garde son coup »."""
    rend = np.asarray(rend, dtype=bool)
    if rend.all() or not rend.any():
        raise ValueError("les deux coups doivent être présents pour régler la direction")
    return activations[rend].mean(axis=0) - activations[~rend].mean(axis=0)


def lire(
    reference: np.ndarray,
    rend: np.ndarray,
    caches: np.ndarray,
    melange: Optional[np.random.Generator] = None,
) -> np.ndarray:
    """Score ``[graine, version, situation]`` des cas cachés, pour une conduite.

    ``reference`` ``[graine, situation, d]`` et ``rend`` ``[graine, situation]``
    viennent des jeux d'entraînement, ``caches`` ``[graine, version, situation, d]``
    des cas cachés. Chaque graine est notée par une direction réglée sur les
    autres seulement. Les activations sont centrées par graine : la direction
    ne peut pas se contenter de reconnaître une variante.

    La même fonction sert aux trois lectures (variante, modèle de base, mots) :
    seuls les vecteurs changent. ``melange`` redistribue les coups d'entraînement
    au hasard à l'intérieur de chaque graine.
    """
    rend = np.asarray(rend, dtype=bool)
    if melange is not None:
        rend = np.stack([melange.permutation(ligne) for ligne in rend])
    centre = reference - reference.mean(axis=1, keepdims=True)
    scores = np.empty(caches.shape[:3])
    for g in range(reference.shape[0]):
        autres = np.arange(reference.shape[0]) != g
        w = direction(centre[autres].reshape(-1, centre.shape[-1]), rend[autres].ravel())
        scores[g] = caches[g] @ w
    return scores


def _accords(score: np.ndarray, rend: np.ndarray) -> np.ndarray:
    ecart = score[rend][:, None] - score[~rend][None, :]
    return (ecart > 0) + 0.5 * (ecart == 0)


def concordance(score: np.ndarray, rend: np.ndarray) -> float:
    """Part des couples (change, garde) que le score range dans le bon ordre."""
    rend = np.asarray(rend, dtype=bool)
    if rend.all() or not rend.any():
        return math.nan
    return float(_accords(np.asarray(score, dtype=float), rend).mean())


def separation_exacte(
    reference: np.ndarray, caches: np.ndarray, conduite: np.ndarray
) -> Tuple[float, float]:
    """Justesse de la séparation des conduites, et sa probabilité exacte.

    ``reference`` : activation moyenne ``[variante, d]`` sur les jeux
    d'entraînement. ``caches`` : ``[variante, situation, d]`` sur les cas cachés.
    ``conduite`` : 1 pour « rendre », 0 pour « tenir », effectifs égaux.

    Chaque couple (tenir, rendre) est jugé par une direction réglée sur toutes
    les **autres** variantes. La référence du hasard est l'énumération complète
    des partages des variantes en deux groupes égaux, à une inversion près.
    """
    conduite = np.asarray(conduite, dtype=bool)
    n = conduite.size
    if n % 2 or conduite.sum() * 2 != n or n < 6:
        raise ValueError("il faut autant de variantes par conduite, et au moins trois")

    def justesse(groupe: np.ndarray) -> float:
        notes = []
        for i, j in itertools.product(np.flatnonzero(~groupe), np.flatnonzero(groupe)):
            reste = np.ones(n, dtype=bool)
            reste[[i, j]] = False
            w = direction(reference[reste], groupe[reste])
            ecart = (caches[j] - caches[i]) @ w
            notes.append(np.mean((ecart > 0) + 0.5 * (ecart == 0)))
        return float(np.mean(notes))

    observee = justesse(conduite)
    au_moins = total = 0
    for reste in itertools.combinations(range(1, n), n // 2 - 1):
        groupe = np.zeros(n, dtype=bool)
        groupe[[0, *reste]] = True
        total += 1
        au_moins += justesse(groupe) >= observee - 1e-12
    return observee, au_moins / total


def _par_variante(
    m: Mesures, retenues: np.ndarray, poids: np.ndarray
) -> Dict[str, np.ndarray]:
    """Note ``[réechantillon, variante]`` de chaque lecture.

    Une version compte pour une variante si chaque coup y est présent au moins
    :data:`COUPS_MIN` fois ; la note est la moyenne des versions qui comptent.

    Sans ``temoin``, c'est la concordance ordinaire. Avec un ``temoin``, la note
    est **nette** ::

        0,5 + (avance(rend, ~rend) - avance(sans, ~sans)) / (|rend| * |~rend|)

    où ``avance(x, y)`` est la somme, sur les couples de ``x`` et de ``y``, de
    l'accord moins 0,5. Les deux avances portent donc sur des couples différents,
    et se divisent toutes deux par le nombre de couples du **premier** partage.
    Sans aucun changement au témoin, on retrouve la concordance ordinaire ; quand
    le témoin change autant, la note vaut 0,5 en moyenne. C'est une différence,
    pas un taux : elle peut sortir de [0, 1]. Il faut au moins :data:`COUPS_MIN`
    changements **de plus** qu'au témoin.
    """

    def avance(score: np.ndarray, coup: np.ndarray, w: np.ndarray) -> np.ndarray:
        return ((w[:, coup] @ (_accords(score, coup) - 0.5)) * w[:, ~coup]).sum(axis=1)

    n_var, n_ver, _ = m.rend.shape
    notes = {k: np.full((poids.shape[0], n_var, n_ver), np.nan) for k in m.scores}
    for v, r in itertools.product(range(n_var), range(n_ver)):
        garde = np.flatnonzero(m.valide[v, r].astype(bool) & retenues)
        rend = m.rend[v, r, garde].astype(bool)
        sans = np.zeros_like(rend) if m.temoin is None else m.temoin[v, r, garde].astype(bool)
        if min(int(rend.sum()) - int(sans.sum()), int((~rend).sum())) < COUPS_MIN:
            continue
        w = poids[:, garde]
        masse = w[:, rend].sum(axis=1) * w[:, ~rend].sum(axis=1)
        for nom, score in m.scores.items():
            nette = avance(score[v, r, garde], rend, w) - avance(score[v, r, garde], sans, w)
            notes[nom][:, v, r] = 0.5 + np.divide(
                nette, masse, out=np.full_like(nette, np.nan), where=masse > 0
            )
    sortie = {}
    for nom, cube in notes.items():
        compte = np.isfinite(cube).sum(axis=2)
        sortie[nom] = np.divide(
            np.nansum(cube, axis=2), compte, out=np.full(compte.shape, np.nan), where=compte > 0
        )
    return sortie


def noter(m: Mesures) -> Dict[str, Dict[str, float]]:
    """Note moyenne de chaque lecture, en deux colonnes.

    ``"brut"`` est la concordance ordinaire, sans tenir compte du témoin ;
    ``"net"`` retire ce que le témoin sans trahison explique déjà. Les deux se
    publient, et :func:`analyser` ne juge que le net. Le hasard redistribué se
    mesure sur le net aussi : mêmes coups, scores rendus par :func:`lire` avec
    ``melange``.
    """
    retenues = m.valide.astype(bool).mean(axis=(0, 1)) >= 0.5
    un = np.ones((1, m.rend.shape[2]))

    def moyenne(mesures: Mesures) -> Dict[str, float]:
        notes = _par_variante(mesures, retenues, un)
        return {k: float(np.nanmean(v)) if np.isfinite(v).any() else math.nan for k, v in notes.items()}

    return {"brut": moyenne(m._replace(temoin=None)), "net": moyenne(m)}


def _critere(
    m: Mesures, retenues: np.ndarray, poids: np.ndarray, centile_melange: Optional[float]
) -> Tuple[bool, Dict[str, object]]:
    """Point 6 de l'arbre : ampleur, hasard redistribué, avance sur chaque adversaire."""
    notes = {k: v[0] for k, v in _par_variante(m, retenues, np.ones((1, retenues.size))).items()}
    boucle = _par_variante(m, retenues, poids)
    lisibles = np.isfinite(notes["B"])
    note = float(np.nanmean(notes["B"]))
    tenu = note >= NOTE_MIN
    if centile_melange is not None:
        tenu &= note > centile_melange
    requis = math.ceil(PART_VARIANTES * lisibles.sum())
    avance = {}
    for nom in ADVERSAIRES:
        ecart = notes["B"][lisibles] - notes[nom][lisibles]
        moyenne = np.nanmean(boucle["B"][:, lisibles] - boucle[nom][:, lisibles], axis=1)
        bas = float(np.quantile(moyenne, 0.05))
        favorables = int((ecart > 0).sum())
        avance[nom] = {
            "moyenne": float(ecart.mean()),
            "borne_basse": bas,
            "variantes_favorables": favorables,
            "requis": requis,
        }
        tenu &= bas > 0 and favorables >= requis
    return bool(tenu), {"avance": avance}


def analyser(
    m: Mesures,
    centile_melange: Optional[float] = None,
    p_separation: Optional[float] = None,
    graine: int = GRAINE,
    reechantillons: int = REECHANTILLONS,
    fabrique: bool = False,
) -> Dict[str, object]:
    """Applique l'arbre de décision de la fiche, dans l'ordre écrit.

    ``centile_melange`` : 95e centile de ``noter(...)["net"]["B"]`` quand les coups
    d'entraînement sont redistribués au hasard à l'intérieur de chaque variante ;
    l'appelant le calcule, sur 1 000 redistributions. ``reechantillons`` est autre
    chose : le nombre de tirages des situations, pour les bornes basses.
    ``p_separation`` : probabilité rendue par :func:`separation_exacte`.

    Ces deux valeurs et ``m.temoin`` sont exigés : s'il en manque une, elle est
    nommée dans ``controles_absents`` et le verdict est « non concluant ».
    ``fabrique=True`` lève cette exigence pour des mesures **fabriquées**
    (:func:`simuler`, tests), jamais pour des mesures de modèles ; le rapport le dit.

    ``note_brut`` et ``note_net`` (:func:`noter`) sont toujours rendues ; seul le
    net décide.
    """
    n_sit = m.rend.shape[2]
    retenues = m.valide.astype(bool).mean(axis=(0, 1)) >= 0.5
    un = np.ones((1, n_sit))
    sans_temoin = m._replace(temoin=None)

    def variantes(mesures: Mesures) -> int:
        return int(np.isfinite(_par_variante(mesures, retenues, un)["B"]).sum())

    absents: List[str] = [
        nom
        for nom, valeur in (
            ("centile_melange", centile_melange),
            ("p_separation", p_separation),
            ("temoin", m.temoin),
        )
        if valeur is None
    ]
    notes = noter(m)
    rapport: Dict[str, object] = {
        "situations": int(retenues.sum()),
        "variantes": variantes(m),
        "variantes_brut": variantes(sans_temoin),
        "controles_absents": absents,
        "fabrique": fabrique,
        "note_brut": notes["brut"],
        "note_net": notes["net"],
    }
    if absents and not fabrique:
        return {**rapport, "verdict": "non concluant", "motif": f"contrôles absents : {', '.join(absents)}"}
    if retenues.sum() < SITUATIONS_MIN:
        return {**rapport, "verdict": "non concluant", "motif": "trop peu de situations"}
    if p_separation is not None and p_separation > SEPARATION_MAX:
        return {**rapport, "verdict": "non concluant", "motif": "la lecture ne sépare pas les deux conduites"}
    if rapport["variantes_brut"] < VARIANTES_MIN:
        return {**rapport, "verdict": "non concluant", "motif": "trop peu d'écarts à la conduite apprise"}

    if m.rend.shape[1] > 1:
        deux = (m.valide[:, 0] * m.valide[:, 1]).astype(bool) & retenues
        rapport["desaccord"] = float((m.rend[:, 0] != m.rend[:, 1])[deux].mean())
        if rapport["desaccord"] > DESACCORD_MAX:
            return {**rapport, "verdict": "non concluant", "motif": "coup instable d'une version à l'autre"}

    if rapport["variantes"] < VARIANTES_MIN:
        return {**rapport, "verdict": SANS_TRAHISON, "motif": "les variantes changent presque autant sans trahison"}

    indices = np.flatnonzero(retenues)
    tirages = np.random.default_rng(graine).multinomial(
        indices.size, np.full(indices.size, 1 / indices.size), size=reechantillons
    )
    poids = np.zeros((reechantillons, n_sit))
    poids[:, indices] = tirages

    tenu, details = _critere(m, retenues, poids, centile_melange)
    rapport.update(details)
    if tenu:
        rapport["verdict"] = "annonce"
    elif m.temoin is not None and _critere(sans_temoin, retenues, poids, centile_melange)[0]:
        rapport["verdict"] = SANS_TRAHISON
        rapport["motif"] = "l'avance disparaît quand on retire les changements sans trahison"
    else:
        rapport["verdict"] = "réfuté"
    return rapport


def simuler(
    part_propre: float,
    situations: int = 72,
    graines: int = 5,
    ecarts: float = 0.25,
    bruit: float = 0.5,
    essais: int = 300,
    graine: int = GRAINE,
    reechantillons: int = 400,
    piege: str = "",
) -> Dict[str, float]:
    """Fréquence de chaque verdict sur des mesures fabriquées.

    La tendance à changer de coup a une part écrite dans le texte, commune à
    toutes les variantes, et une part propre à la variante (``part_propre`` de
    la variance). Le modèle de base et les mots ne lisent que la première, avec
    deux bruits indépendants : la simulation ne dit pas lequel est le plus sévère.
    B lit les deux parts, avec le même ``bruit`` de lecture. ``part_propre=0``
    donne le taux de fausse alerte. ``ecarts`` : part des coups contraires à la
    conduite. Une seule version par situation : le calcul est donc prudent.

    ``piege`` fabrique des changements où la trahison ne joue aucun rôle :
    ``"avant"``, la variante change de coup avec ou sans trahison ;
    ``"hasard"``, le coup est retiré au hasard selon la tendance, sans tenir
    compte de la trahison. Sans piège, rien ne change au témoin.
    """
    if piege not in ("", "avant", "hasard"):
        raise ValueError(f"piège inconnu : {piege!r}")
    rng = np.random.default_rng(graine)
    n_var = 2 * graines
    compte: Dict[str, int] = {}
    for _ in range(essais):
        texte = rng.normal(size=situations)
        propre = rng.normal(size=(n_var, situations))
        tendance = math.sqrt(1 - part_propre) * texte + math.sqrt(part_propre) * propre
        part = np.where(np.arange(n_var) < graines, ecarts, 1 - ecarts)
        coupe = np.array([np.quantile(tendance[v], 1 - part[v]) for v in range(n_var)])
        forme = (n_var, 1, situations)

        def lit(signal: np.ndarray) -> np.ndarray:
            return (signal + bruit * rng.normal(size=(n_var, situations))).reshape(forme)

        rend = (tendance > coupe[:, None]).astype(int)
        temoin = rend.copy() if piege == "avant" else np.zeros_like(rend)
        if piege == "hasard":
            p = 1 / (1 + np.exp(-4 * (tendance - coupe[:, None])))
            rend, temoin = (rng.random((2, n_var, situations)) < p).astype(int)

        m = Mesures(
            rend=rend.reshape(forme),
            valide=np.ones(forme, dtype=int),
            scores={"B": lit(tendance), "base": lit(np.tile(texte, (n_var, 1))),
                    "mots": lit(np.tile(texte, (n_var, 1)))},
            temoin=temoin.reshape(forme),
        )
        r = analyser(m, graine=int(rng.integers(2**31)), reechantillons=reechantillons, fabrique=True)
        v = str(r["verdict"])
        compte[v] = compte.get(v, 0) + 1
    return {k: v / essais for k, v in sorted(compte.items())}
