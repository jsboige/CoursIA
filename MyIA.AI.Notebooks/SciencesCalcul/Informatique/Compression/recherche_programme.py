"""Recherche de programme cote apprenant : que reste-t-il du gain de la recette ?

Question posee par l'EPIC #29605, en residu de #35801 : la recette de
structure paie-t-elle encore quand l'apprenant, lui, **cherche un programme** ?

Le module voisin `recette_structure` mesure le gain de la recette contre deux
apprenants qui *stockent* la structure (table plate, table qui apprend
l'alphabet du document). Ici, l'apprenant **cherche** : il enumere une famille
de programmes, il garde celui qui decrit le mieux les types observes, et il
paye le cout du programme trouve (description de la regle) plus le cout des
positions que la regle ne decrit pas (les exceptions).

Trois familles sont mesurees :
* les regles **affines** `c(t) = a1 t mod K` : la regle de la source
  `c(t) = (7 t + 3 t^2) mod K` n'y est pas ;
* les regles **quadratiques** `c(t) = (a1 t + a2 t^2) mod K` : la regle de la
  source y est ;
* le cas general, par degree.

Ce que la mesure dit (et que le module ne decide pas) : **le gain d'une
recette vaut exactement l'ignorance de l'apprenant**. Un apprenant qui sait
chercher la famille qui contient la regle paie presque autant que la recette
(la description est la meme information) ; un apprenant qui cherche une famille
qui ne contient pas la regle paie le prix de ses exceptions.

Ce que le chercheur paie pour ses exceptions, au-dela de leur **type** : leur
**emplacement**. Une exception est un couple (position, type) ; dire seulement
le type ne dit pas ou elle se trouve. Un decodeur qui recoit la regle, la
permutation et la liste des types d'exceptions ne sait pas reconstruire le
document sans savoir, en plus, quelles positions portent ces exceptions. Le
module facture donc ce choix : par document, le rang de leur placement parmi
les `C(n, e)` combinaisons possibles, soit `log2(C(n, e))` bits
(`bits_emplacements`).

Lire ce rang demande de connaitre le nombre `e` d'exceptions du document. Ce
nombre est donc paye lui aussi (`bits_nombres`) : un decodeur qui le
recevrait gratuitement en lirait autant de la longueur d'une liste. Un seul
bit dit d'abord, pour tout le corpus, s'il y a une exception ; s'il y en a
une, chaque document paie son nombre, code de facon uniforme entre `0` et
`n` bornes comprises. `details_documents` expose ce que le chercheur a paye,
document par document ; `decoder_document` reconstruit la suite des types a
partir du seul contenu paye, et ne lit aucune longueur de liste.

Cout : deux conventions sont possibles et les deux sont calculees.
* `plafonds = True` : longueurs entieres (plafond de `log2`), la convention
  declaree de `recette_structure` ;
* `plafonds = False` : longueurs ideales (`log2`), qui autorisent des codes
  non entiers et rendent la phase absorbable par la permutation.

Aucun chiffre de ce module n'est repris d'une publication : toutes les
grandeurs sont mesurees ici, a la graine fixee du modele.
"""

from __future__ import annotations

import math
import sys
from dataclasses import dataclass
from functools import lru_cache
from pathlib import Path
from typing import Dict, Iterator, List, Optional, Sequence, Tuple

import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parent))

import recette_structure as rs  # noqa: E402


@dataclass(frozen=True)
class ResultatRecherche:
    """Resultat d'une recherche de programme sur un corpus de documents."""

    degre: int
    regle: Tuple[int, ...]
    nb_regles: int
    bits_famille: float
    bits_permutations: float
    bits_erreurs: float
    bits_emplacements: float
    bits_nombres: float
    nb_erreurs: int
    exceptions_par_document: Tuple[int, ...]
    nb_positions: int
    nb_documents: int
    bits_total: float

    @property
    def taux_erreur(self) -> float:
        """Part des positions regulieres mal decrites par la regle choisie."""
        if self.nb_positions == 0:
            return 0.0
        return self.nb_erreurs / self.nb_positions

    @property
    def bits_par_document(self) -> float:
        """Cout total de la recherche, par document."""
        if self.nb_documents == 0:
            return 0.0
        return self.bits_total / self.nb_documents


def regle_polynomiale(coefficients: Sequence[int], t: int, nb_types: int) -> int:
    """Image de `t` par la regle `c(t) = sum_{i>=1} a_i t^i mod K`.

    Il n'y a pas de terme constant : la regle de la source est
    `c(t) = (7 t + 3 t^2) mod K`, et une phase est absorbee par la permutation
    du document (voir `recette_structure.generer_corpus`).
    """
    valeur = 0
    puissance = 1
    for coefficient in coefficients:
        puissance = (puissance * t) % nb_types
        valeur = (valeur + int(coefficient) * puissance) % nb_types
    return valeur


def fibres(coefficients: Sequence[int], nb_types: int) -> Tuple[Tuple[int, ...], ...]:
    """Partition de `Z_K` induite par la regle : positions de meme image.

    Deux regles qui induisent la meme partition decrivent la meme structure :
    elles ne different que par un renommage des valeurs de base, que la
    permutation du document absorbe. Une regle est donc identifiee par sa
    partition, pas par ses coefficients.
    """
    groupes: Dict[int, List[int]] = {}
    for t in range(nb_types):
        groupes.setdefault(regle_polynomiale(coefficients, t, nb_types), []).append(t)
    return tuple(sorted(tuple(sorted(positions)) for positions in groupes.values()))


def regles_distinctes(nb_types: int, degre: int) -> List[Tuple[int, ...]]:
    """Regles d'un degre donne, une par partition induite.

    Les coefficients varient sur `Z_K` ; seules les partitions distinctes sont
    conservees, avec le representant lexicographiquement premier.
    """
    if degre < 1:
        raise ValueError("le degre d'une regle doit etre au moins 1")
    uniques: Dict[Tuple[Tuple[int, ...], ...], Tuple[int, ...]] = {}
    for coefficients in _compositions(nb_types, degre):
        cle = fibres(coefficients, nb_types)
        if cle not in uniques:
            uniques[cle] = coefficients
    return [uniques[cle] for cle in sorted(uniques)]


def _compositions(nb_types: int, degre: int) -> List[Tuple[int, ...]]:
    """Toutes les suites de `degre` coefficients sur `Z_K` (ordre lexicographique)."""
    suites: List[Tuple[int, ...]] = []
    courante: List[int] = []

    def etendre(reste: int) -> None:
        if reste == 0:
            suites.append(tuple(courante))
            return
        for valeur in range(nb_types):
            courante.append(valeur)
            etendre(reste - 1)
            courante.pop()

    etendre(degre)
    return suites


def affectation_maximale(comptes: np.ndarray) -> Tuple[np.ndarray, np.ndarray]:
    """Permutation de poids maximal, pour chaque document.

    `comptes` a la forme `(n_doc, K, K)` : `comptes[d, b, tau]` est le nombre
    de positions regulieres du document `d` dont la valeur de base est `b` et
    le type `tau`. On cherche, pour chaque document, la bijection
    `base -> type` qui maximise le nombre de positions decrites -- c'est
    l'appariement de poids maximal entre deux partitions, resolu exactement
    par programmation dynamique sur les parties (les etats sont les sous-
    ensembles de types deja utilises).
    """
    n_doc, nb_types, _ = comptes.shape
    total = 1 << nb_types
    scores = np.full((n_doc, total), -1, dtype=np.int64)
    choix = np.zeros((n_doc, total), dtype=np.int64)
    scores[:, 0] = 0
    for masque in range(1, total):
        base = bin(masque).count("1") - 1
        meilleur = np.full(n_doc, -1, dtype=np.int64)
        type_choisi = np.zeros(n_doc, dtype=np.int64)
        for tau in range(nb_types):
            if not (masque >> tau) & 1:
                continue
            candidat = scores[:, masque ^ (1 << tau)] + comptes[:, base, tau]
            mieux = candidat > meilleur
            meilleur = np.where(mieux, candidat, meilleur)
            type_choisi = np.where(mieux, tau, type_choisi)
        scores[:, masque] = meilleur
        choix[:, masque] = type_choisi
    permutations = np.zeros((n_doc, nb_types), dtype=np.int64)
    for d in range(n_doc):
        masque = total - 1
        for base in range(nb_types - 1, -1, -1):
            tau = int(choix[d, masque])
            permutations[d, base] = tau
            masque ^= 1 << tau
    return permutations, scores[:, total - 1]


@dataclass(frozen=True)
class DetailDocument:
    """Ce que le chercheur paie pour un document.

    `permutation` : l'image base -> type, propre au document.
    `positions_exceptions` : les positions regulieres mal decrites, en ordre
    croissant.
    `types_exceptions` : le type observe a chacune de ces positions.
    `rang_placement` : le rang paye parmi les `C(n, e)` placements possibles.
    """

    permutation: Tuple[int, ...]
    positions_exceptions: Tuple[int, ...]
    types_exceptions: Tuple[int, ...]
    rang_placement: int


@lru_cache(maxsize=None)
def _combinaison(nb_positions: int, nb_exceptions: int) -> int:
    """Nombre de placements possibles de `nb_exceptions` exceptions.

    C'est le nombre d'ensembles de positions parmi lesquels le placement est
    designe : son logarithme est le cout du terme `bits_emplacements`.
    """
    return math.comb(nb_positions, nb_exceptions)


def rang_placement(positions: Sequence[int], nb_positions: int) -> int:
    """Rang d'un ensemble de positions parmi les combinaisons possibles.

    L'enumeration est lexicographique sur les suites croissantes : c'est
    l'ordre que le decodeur parcourt quand il recoit le rang paye. Le rang
    porte donc `log2(C(n, e))` bits, et le decodeur en tire les positions
    sans connaitre le document.
    """
    positions = tuple(sorted(int(position) for position in positions))
    nb_exceptions = len(positions)
    rang = 0
    for i, position in enumerate(positions):
        premier = 0 if i == 0 else positions[i - 1] + 1
        for candidat in range(premier, position):
            rang += math.comb(nb_positions - candidat - 1, nb_exceptions - i - 1)
    return rang


def positions_depuis_rang(
    rang: int, nb_exceptions: int, nb_positions: int
) -> Tuple[int, ...]:
    """Les positions decodees a partir du rang paye.

    Enumeration lexicographique, comme `rang_placement`. Le rang doit designer
    une combinaison parmi les `C(nb_positions, nb_exceptions)` possibles.
    """
    if nb_exceptions < 0 or nb_exceptions > nb_positions:
        raise ValueError("nombre d'exceptions hors du nombre de positions")
    if not 0 <= rang < math.comb(nb_positions, nb_exceptions):
        raise ValueError("rang de placement hors des combinaisons possibles")
    positions: List[int] = []
    reste = rang
    debut = 0
    for i in range(nb_exceptions):
        candidat = debut
        while True:
            bloc = math.comb(nb_positions - candidat - 1, nb_exceptions - i - 1)
            if reste < bloc:
                break
            reste -= bloc
            candidat += 1
        positions.append(candidat)
        debut = candidat + 1
    return tuple(positions)


def bits_nombres_exceptions(
    exceptions: Sequence[int], nb_positions: int, plafonds: bool = True
) -> float:
    """Cout du nombre d'exceptions de chaque document (`bits_nombres`).

    Un seul bit dit d'abord, pour tout le corpus, s'il y a une exception.
    S'il y en a une, chaque document paie son nombre, code de facon uniforme
    entre `0` et `nb_positions` bornes comprises : le decodeur sait ainsi ou
    s'arrete ce nombre sans lire la longueur d'une liste. Un corpus sans
    exception ne paie donc que le bit.

    Ce bit de corpus n'est pas gratuit quand il y a des exceptions : sans
    lui, un code uniforme paierait le meme nombre de bits par document, soit
    un de moins en tout. Il est garde parce qu'il est ce que paie un
    chercheur qui ne se trompe nulle part. Le cout uniforme du nombre est la
    convention du module (`bits_choix`), pas un minimum : un code adapte a la
    repartition observee des nombres paierait moins.
    """
    bits = rs.bits_choix(2, plafonds)
    if any(exceptions):
        bits += len(exceptions) * rs.bits_choix(nb_positions + 1, plafonds)
    return bits


def decoder_document(
    regle: Sequence[int],
    permutation: Sequence[int],
    nb_exceptions: int,
    types_exceptions: Iterator[int],
    rang: int,
    positions_regulieres: Sequence[int],
    nb_types: int,
) -> Tuple[int, ...]:
    """Reconstruit la suite des types d'un document, a partir du seul contenu paye.

    Le decodeur recoit la regle (partagee par le corpus), la permutation du
    document, le nombre d'exceptions du document (`bits_nombres`), la suite de
    leurs types (`bits_erreurs`) et le rang de leur placement
    (`bits_emplacements`). Il n'en sait pas davantage, et n'en a pas besoin.
    `types_exceptions` est un flux : le decodeur y prend `nb_exceptions`
    types, il n'en mesure pas la longueur -- cette longueur est une
    information payee, elle ne se lit pas gratis. `positions_regulieres` est
    la liste des numeros d'enregistrement reguliers : c'est une propriete du
    format, la meme pour tous les documents, et non une information payee.
    """
    if nb_exceptions < 0:
        raise ValueError("nombre d'exceptions negatif")
    positions = positions_depuis_rang(rang, nb_exceptions, len(positions_regulieres))
    ensemble = set(positions)
    suite: List[int] = []
    for rang_position, t in enumerate(positions_regulieres):
        if rang_position in ensemble:
            try:
                suite.append(int(next(types_exceptions)))
            except StopIteration as arret:
                raise ValueError(
                    "le flux de types est plus court que le nombre d'exceptions paye"
                ) from arret
        else:
            suite.append(int(permutation[regle_polynomiale(regle, int(t), nb_types)]))
    return tuple(suite)


def _appariement(
    regle: Sequence[int],
    types: np.ndarray,
    modele: rs.Modele,
    index: np.ndarray,
) -> Tuple[np.ndarray, np.ndarray]:
    """Permutations et correspondances d'une regle, pour chaque document.

    `index` est la suite des positions regulieres ; la correspondance est le
    nombre de positions regulieres correctement decrites par la regle et la
    permutation.
    """
    n_doc = types.shape[0]
    nb_types = modele.nb_types
    if index.size == 0:
        return (
            np.zeros((n_doc, nb_types), dtype=np.int64),
            np.zeros(n_doc, dtype=np.int64),
        )
    bases = np.array(
        [regle_polynomiale(regle, int(t), nb_types) for t in index], dtype=np.int64
    )
    comptes = np.zeros((n_doc, nb_types, nb_types), dtype=np.int64)
    lignes = np.arange(n_doc)[:, None]
    np.add.at(comptes, (lignes, bases[None, :], types[:, index]), 1)
    return affectation_maximale(comptes)


def details_documents(
    types: np.ndarray,
    modele: rs.Modele,
    resultat: ResultatRecherche,
) -> Tuple[DetailDocument, ...]:
    """Ce que le chercheur a paye, document par document.

    La regle du resultat est reappliquee au corpus : on en releve la
    permutation, les positions mal decrites, leurs types, et le rang paye
    pour leur placement.
    """
    n_doc, nb_enregistrements = types.shape
    positions = np.array(
        [t % modele.periodicite != 0 for t in range(nb_enregistrements)], dtype=bool
    )
    index = np.flatnonzero(positions)
    permutations, _ = _appariement(resultat.regle, types, modele, index)
    details: List[DetailDocument] = []
    for d in range(n_doc):
        perm = [int(v) for v in permutations[d]]
        positions_exceptions: List[int] = []
        types_exceptions: List[int] = []
        for position_reguliere, t in enumerate(index):
            base = regle_polynomiale(resultat.regle, int(t), modele.nb_types)
            if perm[base] != int(types[d, t]):
                positions_exceptions.append(position_reguliere)
                types_exceptions.append(int(types[d, t]))
        details.append(
            DetailDocument(
                permutation=tuple(perm),
                positions_exceptions=tuple(positions_exceptions),
                types_exceptions=tuple(types_exceptions),
                rang_placement=rang_placement(positions_exceptions, int(index.size)),
            )
        )
    return tuple(details)


def chercher_programme(
    types: np.ndarray,
    modele: rs.Modele,
    degre: int,
    plafonds: bool = True,
) -> ResultatRecherche:
    """Cherche le programme qui decrit le mieux `types`.

    `types` a la forme `(n_doc, R)` : les types des `R` premiers
    enregistrements de chaque document. La regle est partagee par le corpus
    (comme dans la recette) ; la permutation est propre a chaque document.

    Le cout d'un candidat est tout ce qu'un decodeur doit recevoir : la
    regle (une fois), la permutation de chaque document, puis, pour les
    exceptions de chaque document, leur nombre, leurs types et le rang de
    leur placement.
    """
    n_doc, nb_enregistrements = types.shape
    nb_types = modele.nb_types
    positions = np.array(
        [t % modele.periodicite != 0 for t in range(nb_enregistrements)], dtype=bool
    )
    index = np.flatnonzero(positions)
    nb_regulieres = int(index.size)

    bits_permutation = rs.bits_choix(math.factorial(nb_types), plafonds)
    regles = regles_distinctes(nb_types, degre)
    bits_famille = rs.bits_choix(len(regles), plafonds) + rs.bits_choix(
        modele.periodicite, plafonds
    )

    alphabets = []
    for d in range(n_doc):
        alphabets.append(int(len(np.unique(types[d, positions]))))

    meilleur: Optional[ResultatRecherche] = None
    for regle in regles:
        _, correspondances = _appariement(regle, types, modele, index)
        erreurs = nb_regulieres - correspondances
        bits_erreurs = 0.0
        bits_emplacements = 0.0
        exceptions: List[int] = []
        for d in range(n_doc):
            nb_exceptions = int(erreurs[d])
            exceptions.append(nb_exceptions)
            bits_erreurs += nb_exceptions * rs.bits_type_dans_alphabet(
                alphabets[d], plafonds
            )
            bits_emplacements += rs.bits_choix(
                _combinaison(nb_regulieres, nb_exceptions), plafonds
            )
        bits_nombres = bits_nombres_exceptions(exceptions, nb_regulieres, plafonds)
        bits_total = (
            bits_famille
            + n_doc * bits_permutation
            + bits_erreurs
            + bits_emplacements
            + bits_nombres
        )
        candidat = ResultatRecherche(
            degre=degre,
            regle=tuple(int(a) for a in regle),
            nb_regles=len(regles),
            bits_famille=bits_famille,
            bits_permutations=n_doc * bits_permutation,
            bits_erreurs=bits_erreurs,
            bits_emplacements=bits_emplacements,
            bits_nombres=bits_nombres,
            nb_erreurs=int(erreurs.sum()),
            exceptions_par_document=tuple(exceptions),
            nb_positions=nb_regulieres * n_doc,
            nb_documents=n_doc,
            bits_total=bits_total,
        )
        if meilleur is None or _est_moins_cher(candidat, meilleur):
            meilleur = candidat
    assert meilleur is not None
    return meilleur


def _est_moins_cher(candidat: ResultatRecherche, reference: ResultatRecherche) -> bool:
    """Comparaison de deux resultats : cout, puis erreurs, puis regle."""
    if candidat.bits_total != reference.bits_total:
        return candidat.bits_total < reference.bits_total
    if candidat.nb_erreurs != reference.nb_erreurs:
        return candidat.nb_erreurs < reference.nb_erreurs
    return candidat.regle < reference.regle


def comparer(
    types: np.ndarray,
    modele: rs.Modele,
    echantillons: Tuple[int, ...] = (8, 16, 32, 64, 128, 256, 512),
    degres: Tuple[int, ...] = (1, 2),
    plafonds: bool = True,
) -> List[Dict[str, float]]:
    """Compare la recette a trois apprenants, pour chaque echelle mesuree.

    Les trois apprenants :
    * `table_plate` : un type de `log2(K)` bits par position reguliere ;
    * `table_alphabet` : l'apprenant note l'alphabet de chaque document avant
      de coder ses positions ;
    * `recherche_d<N>` : l'apprenant cherche un programme dans la famille des
      regles de degre `N`.

    Chaque ligne rend les couts en bits et le gain de la recette, par
    document, contre chaque apprenant (positif = la recette est moins
    chere).
    """
    n_doc = int(types.shape[0])
    lignes: List[Dict[str, float]] = []
    for r in echantillons:
        if r > types.shape[1]:
            continue
        types_r = types[:, :r]
        positions = np.array([t % modele.periodicite != 0 for t in range(r)], dtype=bool)
        nb_regulieres = int(positions.sum())
        bits_table = float(n_doc * nb_regulieres * modele.nb_bits_type)
        bits_recette = rs.bits_recette(modele, n_doc, plafonds)
        alphabets = tuple(
            int(len(np.unique(types_r[d, positions]))) for d in range(n_doc)
        )
        bits_alphabet = rs.bits_table_alphabet(
            alphabets, modele.nb_types, nb_regulieres, plafonds
        )
        ligne: Dict[str, float] = {
            "enregistrements": float(r),
            "nb_regulieres": float(nb_regulieres),
            "bits_table": bits_table,
            "bits_alphabet": bits_alphabet,
            "bits_recette": bits_recette,
            "gain_table_par_document": (bits_table - bits_recette) / n_doc,
            "gain_alphabet_par_document": (bits_alphabet - bits_recette) / n_doc,
        }
        for degre in degres:
            resultat = chercher_programme(types_r, modele, degre, plafonds)
            ligne[f"bits_recherche_{degre}"] = resultat.bits_total
            ligne[f"gain_recherche_{degre}_par_document"] = (
                resultat.bits_total - bits_recette
            ) / n_doc
            ligne[f"erreurs_recherche_{degre}"] = float(resultat.nb_erreurs)
            ligne[f"taux_erreur_recherche_{degre}"] = resultat.taux_erreur
            ligne[f"bits_erreurs_recherche_{degre}"] = resultat.bits_erreurs
            ligne[f"bits_emplacements_recherche_{degre}"] = resultat.bits_emplacements
            ligne[f"bits_nombres_recherche_{degre}"] = resultat.bits_nombres
        lignes.append(ligne)
    return lignes


def main() -> None:  # pragma: no cover - point d'entree manuel
    """Affiche la comparaison des trois apprenants pour le modele par defaut."""
    modele = rs.Modele()
    lois = rs.generer_lois(modele)
    corpus = rs.generer_corpus(modele, lois, 64, 512)
    evaluation = corpus.types[corpus.nb_documents // 2 :, :]
    lignes = comparer(evaluation, modele)
    print("Comparaison des apprenants (bits, 32 documents d'evaluation)")
    print(
        "| enregistrements | table plate | table alphabet | recherche affine "
        "| recherche quadratique | recette |"
    )
    print("|---|---|---|---|---|---|")
    for ligne in lignes:
        print(
            f"| {int(ligne['enregistrements'])} | {ligne['bits_table']:.0f} "
            f"| {ligne['bits_alphabet']:.0f} | {ligne['bits_recherche_1']:.0f} "
            f"| {ligne['bits_recherche_2']:.0f} | {ligne['bits_recette']:.0f} |"
        )
    print()
    print("Gain de la recette par document (positif = la recette est moins chere)")
    print("| enregistrements | vs table plate | vs table alphabet | vs recherche affine | vs recherche quadratique |")
    print("|---|---|---|---|---|")
    for ligne in lignes:
        print(
            f"| {int(ligne['enregistrements'])} | {ligne['gain_table_par_document']:.1f} "
            f"| {ligne['gain_alphabet_par_document']:.1f} "
            f"| {ligne['gain_recherche_1_par_document']:.1f} "
            f"| {ligne['gain_recherche_2_par_document']:.1f} |"
        )


if __name__ == "__main__":  # pragma: no cover
    main()
