"""Organe : ce que trois variables binaires observées deux à deux laissent libre.

Le module repond a une question de faisabilite lineaire : etant donne les trois
tables de probabilites deux a deux (XY, XZ, YZ), quelles lois jointes sur
{X, Y, Z} sont compatibles, et que sait-on alors de p(1, 1, 1) ?

Reponse courte : pour trois variables binaires, les marges deux a deux
semblent sur-determiner le triplet, mais elles ne le fixent pas. Elles fixent
12 equations lineaires sur les 8 masses de la loi jointe ; le rang du systeme
est 7, donc le noyau est de dimension 1 et porte le caractere de parite
w(x, y, z) = (-1)^(x + y + z). Toute solution algebrique s'ecrit

    p(i) = origine[i] - s * PARITE[i],     avec s = p(1, 1, 1)

ou `origine` est l'unique solution dont l'atome (1, 1, 1) a masse nulle. Le
parametre s parcourt un intervalle ferme dont les bornes viennent de la
non-negativite des huit masses. Selon les donnees, cet intervalle peut etre
vide : aucune loi compatible n'existe.

Quatre issues, et quatre seulement :

1. contradiction algebrique -- une ligne du systeme reduit s'ecrit 0 = b
   (`obstruction == "lineaire"`, `origine is None`) ;
2. impossibilite de probabilite -- le systeme est soluble, aucune de ses
   solutions n'a ses huit masses positives ou nulles
   (`obstruction == "positivite"`) ;
3. loi unique -- l'intervalle de s est reduit a un point ;
4. intervalle de largeur positive.

L'arithmetique est rationnelle exacte (fractions.Fraction) : aucun flottant,
donc aucune erreur d'arrondi sur les bornes. Les extremites sont les deux lois
ou une masse s'annule : aucune enumeration de sommets n'est necessaire, le
polytope compatible est un segment.

Usage :

    >>> from causal_pairwise_organs import analyser_paires
    >>> res = analyser_paires((4, 1, 1, 4), (4, 1, 1, 4), (4, 1, 1, 4))
    >>> res.faisable
    True
    >>> res.p111_min, res.p111_max
    (Fraction(3, 10), Fraction(2, 5))
    >>> res.origine[0]
    Fraction(7, 10)

Reference bibliographique (cadrage) : J. Henson, R. Lal et M. F. Pusey,
"Theory-independent limits on correlations from generalised Bayesian networks",
arXiv:1405.2572v2, section 4.1 "The triangle" (p. 17), theoreme 23 : a toute
loi du modele correspond une autre loi qui reproduit les marges de deux des
paires, et l'existence d'une telle loi est un probleme de faisabilite
lineaire. Le module ci-dessous traite une question de la meme famille dans le
cas le plus simple, trois variables binaires sans variable latente.
"""

from __future__ import annotations

from dataclasses import dataclass, field
from fractions import Fraction
from itertools import combinations
from typing import Sequence

__all__ = [
    "ATOMS",
    "PARITE",
    "TablePaires",
    "ResultatPaires",
    "analyser_paires",
    "p111_determine_par_parite",
    "parite_compatible",
]

#: Les huit atomes du triplet, dans l'ordre (0,0,0) ... (1,1,1).
ATOMS: tuple[tuple[int, int, int], ...] = (
    (0, 0, 0),
    (0, 0, 1),
    (0, 1, 0),
    (0, 1, 1),
    (1, 0, 0),
    (1, 0, 1),
    (1, 1, 0),
    (1, 1, 1),
)

#: Le caractere de parite w(x, y, z) = (-1)^(x + y + z) : marges deux a deux nulles.
PARITE: tuple[int, ...] = (
    1,
    -1,
    -1,
    1,
    -1,
    1,
    1,
    -1,
)

#: Une table de probabilites deux a deux, dans l'ordre (0,0), (0,1), (1,0), (1,1).
TablePaires = Sequence[Fraction]


@dataclass(frozen=True)
class ResultatPaires:
    """Verdict de l'analyse d'un triplet de tables deux a deux.

    Attributs
    ---------
    faisable :
        Vrai si au moins une loi jointe compatible existe.
    rang :
        Rang du systeme lineaire des marges deux a deux (12 equations, 8 masses).
    dimension_noyau :
        Dimension du noyau homogene ; 1 pour trois variables binaires.
    noyau :
        Base du noyau ; pour trois variables binaires, le caractere de parite.
    p111_min, p111_max :
        Bornes de p(1, 1, 1) sur l'ensemble des lois compatibles ; None si
        l'ensemble est vide.
    lois :
        Les lois jointes compatibles aux sommets du polytope (au plus deux
        points quand le noyau est de dimension 1).
    origine :
        Les huit masses de l'unique solution algebrique dont l'atome (1, 1, 1)
        a masse nulle. Toute solution algebrique du systeme des marges s'ecrit
        p(i) = origine[i] - s * PARITE[i], avec s = p(1, 1, 1) ; une solution
        est une loi compatible si et seulement si ses huit masses sont
        positives ou nulles. `origine` lui-meme n'est en general pas une loi.
        None quand le systeme est contradictoire (obstruction lineaire) ou que
        le noyau n'est pas porte par la parite.
    """

    faisable: bool
    rang: int
    dimension_noyau: int
    noyau: tuple[tuple[int, ...], ...] = ()
    p111_min: Fraction | None = None
    p111_max: Fraction | None = None
    lois: tuple[tuple[Fraction, ...], ...] = ()
    contradictions: tuple[str, ...] = ()
    obstruction: str | None = None
    origine: tuple[Fraction, ...] | None = None

    @property
    def p111_largeur(self) -> Fraction | None:
        """Largeur de l'intervalle des valeurs possibles de p(1, 1, 1)."""
        if self.p111_min is None or self.p111_max is None:
            return None
        return self.p111_max - self.p111_min

    def resume(self) -> str:
        """Phrase de synthese, utilisable dans un carnet ou un rapport."""
        if not self.faisable:
            nature = (
                "contradiction lineaire (0 = b)"
                if self.obstruction == "lineaire"
                else "impossibilite de probabilite (aucune solution non-negative)"
            )
            return (
                "Aucune loi compatible : les trois tables deux a deux se "
                f"contredisent -- {nature} (rang "
                f"{self.rang}, noyau de dimension {self.dimension_noyau})."
            )
        return (
            f"Rang {self.rang}, noyau de dimension {self.dimension_noyau} ; "
            f"p(1, 1, 1) appartient a [{self.p111_min}, {self.p111_max}] "
            f"(largeur {self.p111_largeur})."
        )


def _vers_fraction(valeur: object) -> Fraction:
    """Convertit une entree (int, Fraction, str) en Fraction exacte."""
    if isinstance(valeur, Fraction):
        return valeur
    if isinstance(valeur, int):
        return Fraction(valeur)
    if isinstance(valeur, float):
        raise TypeError(
            "Les tables deux a deux doivent etre rationnelles : "
            f"{valeur!r} est un flottant, dont l'approximation biaiserait les bornes."
        )
    if isinstance(valeur, str):
        return Fraction(valeur)
    raise TypeError(f"Valeur non rationnelle : {valeur!r}")


def _table(table: TablePaires, nom: str) -> tuple[Fraction, Fraction, Fraction, Fraction]:
    """Valide une table a quatre entrees et la renvoie en fractions."""
    if len(table) != 4:
        raise ValueError(f"La table {nom} doit avoir quatre entrees, recu {len(table)}.")
    valeurs = tuple(_vers_fraction(v) for v in table)
    total = sum(valeurs)
    if total.denominator == 1 and total > 1:
        # Table de comptes : (4, 1, 1, 4) est lue comme (4, 1, 1, 4)/10.
        valeurs = tuple(v / total for v in valeurs)
    elif total != 1:
        raise ValueError(
            f"La table {nom} doit sommer a 1, elle somme a {total}."
        )
    if any(v < 0 for v in valeurs):
        raise ValueError(f"La table {nom} porte une entree negative : {valeurs}.")
    return valeurs  # type: ignore[return-value]


def _equations(
    xy: tuple[Fraction, Fraction, Fraction, Fraction],
    xz: tuple[Fraction, Fraction, Fraction, Fraction],
    yz: tuple[Fraction, Fraction, Fraction, Fraction],
) -> list[tuple[list[int], Fraction]]:
    """Les douze equations lineaires des marges deux a deux.

    Chaque equation est un couple (coefficients denses sur les huit atomes,
    membre de droite). L'atome d'indice i porte la masse p_i.
    """
    eqs: list[tuple[list[int], Fraction]] = []

    def ajouter(atomes: tuple[int, int], valeur: Fraction) -> None:
        coefficients = [0] * len(ATOMS)
        for atome in atomes:
            coefficients[atome] = 1
        eqs.append((coefficients, valeur))

    # Marge XY.
    ajouter((0, 1), xy[0])
    ajouter((2, 3), xy[1])
    ajouter((4, 5), xy[2])
    ajouter((6, 7), xy[3])
    # Marge XZ.
    ajouter((0, 2), xz[0])
    ajouter((1, 3), xz[1])
    ajouter((4, 6), xz[2])
    ajouter((5, 7), xz[3])
    # Marge YZ.
    ajouter((0, 4), yz[0])
    ajouter((1, 5), yz[1])
    ajouter((2, 6), yz[2])
    ajouter((3, 7), yz[3])
    return eqs


def _rref(
    eqs: list[tuple[list[int], Fraction]],
) -> tuple[list[list[Fraction]], list[Fraction], list[int], list[str]]:
    """Met le systeme sous forme echelonnee reduite (fraction exacte).

    Renvoie (lignes, membres de droite, colonnes pivots, contradictions). Les
    contradictions sont les lignes 0 = b avec b != 0 : le systeme est alors
    infaisable. Les lignes reduites portent des Fraction (les pivots y valent
    1).
    """
    lignes = [[Fraction(c) for c in sel] for sel, _ in eqs]
    membres = [val for _, val in eqs]
    contradiction: list[str] = []
    pivot_lignes = 0
    colonnes_pivot: list[int] = []
    n = len(lignes[0])
    for col in range(n):
        # Cherche une ligne pivot a partir de la position courante.
        pivot = None
        for r in range(pivot_lignes, len(lignes)):
            if lignes[r][col] != 0:
                pivot = r
                break
        if pivot is None:
            continue
        lignes[pivot_lignes], lignes[pivot] = lignes[pivot], lignes[pivot_lignes]
        membres[pivot_lignes], membres[pivot] = membres[pivot], membres[pivot_lignes]
        # Normalise la ligne pivot (division exacte, jamais un flottant).
        coeff = lignes[pivot_lignes][col]
        lignes[pivot_lignes] = [Fraction(c) / Fraction(coeff) for c in lignes[pivot_lignes]]
        membres[pivot_lignes] = membres[pivot_lignes] / coeff
        # Elimine la colonne sur les autres lignes.
        for r in range(len(lignes)):
            if r == pivot_lignes or lignes[r][col] == 0:
                continue
            facteur = lignes[r][col]
            lignes[r] = [a - facteur * b for a, b in zip(lignes[r], lignes[pivot_lignes])]
            membres[r] = membres[r] - facteur * membres[pivot_lignes]
        colonnes_pivot.append(col)
        pivot_lignes += 1
        if pivot_lignes == len(lignes):
            break
    # Lignes redondantes : 0 = b.
    for r in range(pivot_lignes, len(lignes)):
        if all(c == 0 for c in lignes[r]) and membres[r] != 0:
            contradiction.append(f"0 = {membres[r]}")
    return lignes, membres, colonnes_pivot, contradiction


def _solution_particuliere(
    lignes: list[list[Fraction]],
    membres: list[Fraction],
    pivots: list[int],
    libres: Sequence[int],
) -> tuple[Fraction, ...]:
    """Solution particulière du systeme, variables libres mises a zero."""
    p = [Fraction(0)] * len(lignes[0])
    for i, col in enumerate(pivots):
        total = membres[i]
        for j, c in enumerate(lignes[i]):
            if c != 0 and j != col:
                total -= c * p[j]
        p[col] = total
    for col in libres:
        p[col] = Fraction(0)
    return tuple(p)


def _base_noyau(
    lignes: list[list[Fraction]],
    membres: list[Fraction],
    pivots: list[int],
    libres: Sequence[int],
) -> tuple[tuple[int, ...], ...]:
    """Base du noyau homogene : un vecteur par variable libre.

    Les coefficients sont ramenes a des entiers quand ils sont integraux, et
    l'orientation du vecteur est canonique (premiere composante positive).
    """
    base: list[tuple[int, ...]] = []
    for libre in libres:
        v = [0] * len(lignes[0])
        v[libre] = 1
        for i, col in enumerate(pivots):
            total = -sum(
                c * v[j] for j, c in enumerate(lignes[i]) if c != 0 and j != col
            )
            v[col] = int(total) if total.denominator == 1 else total
        base.append(tuple(v))
    # Orientation canonique : premiere composante positive.
    if base and base[0][0] < 0:
        base = [tuple(-c for c in vecteur) for vecteur in base]
    return tuple(base)


def analyser_paires(
    table_xy: TablePaires,
    table_xz: TablePaires,
    table_yz: TablePaires,
) -> ResultatPaires:
    """Analyse les trois tables deux a deux d'un triplet de variables binaires.

    Parametres
    ----------
    table_xy, table_xz, table_yz :
        Tables de probabilites deux a deux, quatre entrees chacune, dans
        l'ordre (0,0), (0,1), (1,0), (1,1). Les entrees doivent etre
        rationnelles et sommer a 1.

    Renvoie
    -------
    ResultatPaires
        Faisabilite, rang, noyau et intervalle des valeurs de p(1, 1, 1).
    """
    xy = _table(table_xy, "XY")
    xz = _table(table_xz, "XZ")
    yz = _table(table_yz, "YZ")
    eqs = _equations(xy, xz, yz)
    lignes, membres, pivots, contradictions = _rref(eqs)
    rang = len(pivots)
    if contradictions:
        return ResultatPaires(
            faisable=False,
            rang=rang,
            dimension_noyau=len(lignes[0]) - rang,
            contradictions=tuple(contradictions),
            obstruction="lineaire",
        )
    libres = [j for j in range(len(lignes[0])) if j not in set(pivots)]
    noyau = _base_noyau(lignes, membres, pivots, libres)
    if len(noyau) != 1:
        # Cas hors de portée de l'enumeration par sommets (impossible pour
        # trois variables binaires : le noyau est toujours porte par la parite).
        return ResultatPaires(
            faisable=True,
            rang=rang,
            dimension_noyau=len(noyau),
            noyau=noyau,
            contradictions=(),
        )
    v = noyau[0]
    p0 = _solution_particuliere(lignes, membres, pivots, libres)
    # Famille canonique p(i) = origine[i] - s * PARITE[i], avec s = p(1, 1, 1).
    # C'est la famille p0 + t * v reparametree par s : le noyau porte par la
    # parite verifie PARITE[7] = -1, donc t = p0[7] - s.
    origine: tuple[Fraction, ...] | None = None
    if v == PARITE:
        origine = tuple(p0[i] + p0[7] * v[i] for i in range(len(p0)))
    # Bornes de t telles que p0 + t * v >= 0.
    borne_basse: Fraction | None = None
    borne_haute: Fraction | None = None
    for i, coeff in enumerate(v):
        if coeff > 0:
            candidat = -p0[i] / coeff
            borne_basse = candidat if borne_basse is None else max(borne_basse, candidat)
        elif coeff < 0:
            candidat = -p0[i] / coeff
            borne_haute = candidat if borne_haute is None else min(borne_haute, candidat)
    if borne_basse is None or borne_haute is None or borne_basse > borne_haute:
        return ResultatPaires(
            faisable=False,
            rang=rang,
            dimension_noyau=1,
            noyau=noyau,
            contradictions=("aucune loi non-negative sur la famille",),
            obstruction="positivite",
            origine=origine,
        )
    lois = []
    for t in (borne_basse, borne_haute):
        loi = tuple(p0[i] + t * v[i] for i in range(len(p0)))
        lois.append(loi)
    # Ordre canonique : la loi 0 est celle ou p(1, 1, 1) est minimal.
    lois.sort(key=lambda loi: loi[7])
    valeurs_111 = sorted(loi[7] for loi in lois)
    return ResultatPaires(
        faisable=True,
        rang=rang,
        dimension_noyau=1,
        noyau=noyau,
        p111_min=valeurs_111[0],
        p111_max=valeurs_111[-1],
        lois=tuple(lois),
        origine=origine,
    )


def parite_compatible(
    table_xy: TablePaires,
    table_xz: TablePaires,
    table_yz: TablePaires,
) -> tuple[Fraction, Fraction] | None:
    """Plage de parite du triplet compatible avec les marges deux a deux.

    Renvoie l'intervalle des probabilites admissibles pour
    P(X + Y + Z impair), ou None si aucune loi n'est compatible.
    """
    res = analyser_paires(table_xy, table_xz, table_yz)
    if not res.faisable or not res.lois:
        return None
    valeurs = []
    for loi in res.lois:
        impair = sum(loi[i] for i, atome in enumerate(ATOMS) if sum(atome) % 2 == 1)
        valeurs.append(impair)
    return min(valeurs), max(valeurs)


def p111_determine_par_parite(
    table_xy: TablePaires,
    table_xz: TablePaires,
    table_yz: TablePaires,
    p_impair: Fraction,
) -> Fraction | None:
    """p(1, 1, 1) determine par une observation de plus : la parite.

    Une observation supplementaire de la parite du triplet (le bit
    X + Y + Z mod 2, observee sur les memes essais) fixe la valeur de
    p(1, 1, 1) : elle selectionne un point unique de la famille
    p = origine - s * PARITE.

    Renvoie None si la parite observee est hors de la plage compatible avec
    les marges deux a deux (la donnee serait alors incoherente).
    """
    p_impair = _vers_fraction(p_impair)
    plage = parite_compatible(table_xy, table_xz, table_yz)
    if plage is None:
        return None
    bas, haut = plage
    if not (bas <= p_impair <= haut):
        return None
    res = analyser_paires(table_xy, table_xz, table_yz)
    if not res.lois:
        return None
    p0, p1 = res.lois[0], res.lois[1]
    q0 = sum(p0[i] for i, atome in enumerate(ATOMS) if sum(atome) % 2 == 1)
    q1 = sum(p1[i] for i, atome in enumerate(ATOMS) if sum(atome) % 2 == 1)
    y111_0, y111_1 = p0[7], p1[7]
    if q1 == q0:
        return y111_0
    # Interpolation affine : la famille est un segment, la parite y est affine.
    ratio = (p_impair - q0) / (q1 - q0)
    return y111_0 + ratio * (y111_1 - y111_0)
