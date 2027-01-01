"""Composition d'une recette de structure et d'un predicteur neuronal.

Question posee par l'EPIC #29605 (origami Compression et theorie de
l'information) : une **recette de structure** -- un programme deterministe de
decompression, ecrit par un modele de decision, absent du decodeur -- et un
**predicteur neuronal** partage par l'encodeur et le decodeur peuvent-ils se
composer ? A quelle echelle la recette commence-t-elle a payer ?

Le module repond sous forme de modele information-theoretique controle, ou
tout est chiffre en bits.

La source
---------
Une suite de documents. Chaque document est une suite de `R` enregistrements ;
l'enregistrement `t` porte un **type** et une **charge**.

* Le **type** suit, sur les positions *regulieres*, une structure propre au
  document : une permutation `pi` des types et une phase `phi`, appliquees a
  la regle `c(t) = (7 t + 3 t^2) mod K`. Sur les positions *irregulieres* (une
  sur `periodicite`), le type suit une loi generique de Markov.
* La **charge** suit une loi conditionnelle au type (melange de gaussiennes
  tronquees centrees sur le type) : la charge ne dit qu'une partie du type.

Les trois encodeurs
-------------------
1. **l'apprenant qui stocke** (pas de recette) : il *apprend* la structure du
   document, c'est-a-dire qu'il stocke le type de chaque position reguliere --
   une table de `log2(K)` bits par position reguliere. C'est la table *plate* :
   elle ignore que les positions regulieres d'un document n'utilisent qu'un
   sous-ensemble des types ;
2. **l'apprenant qui apprend l'alphabet** : il note d'abord quels types le
   document utilise sur ses positions regulieres (un ensemble parmi les
   `C(K, A)` possibles), puis code chaque position dans cet alphabet. Ce
   second apprenant est plus fort que le premier, et c'est contre lui que le
   gain de la recette doit etre mesure ;
3. **la recette** : il envoie le programme (une fois pour tout le corpus) et,
   par document, la permutation et la phase -- quelques dizaines de bits.

Les trois voies produisent la meme sequence de types ; elles different
seulement par le cout qu'il faut payer pour que le decodeur la connaisse. La
charge est codee par le *meme* predicteur type dans les trois voies : une fois
la structure connue, le predicteur la consomme de facon identique. C'est
precisement ce que le module mesure.

Les trois precautions
---------------------
* les predicteurs sont entraines sur une moitie des documents et evalues sur
  l'autre ;
* un **controle negatif** (predicteur entraine sur des etiquettes melangees)
  verifie qu'un gain de prediction n'est pas un artefact de l'echantillonage ;
* la limite du modele est ecrite dans le module : un apprenant capable de
  *chercher un programme court* verrait son cout passer de `log2(K)` bits par
  position a quelques dizaines de bits, et le gain de la recette
  s'annulerait. Cette recherche de programme est modelisee dans le module
  voisin `recherche_programme` ; le present module mesure les deux apprenants
  qui *stockent* la structure.

Aucun chiffre de ce module n'est repris d'une publication : toutes les
grandeurs sont mesurees ici, a la graine fixee.
"""

from __future__ import annotations

import math
from dataclasses import dataclass
from typing import Dict, List, Optional, Tuple

import numpy as np


@dataclass(frozen=True)
class Modele:
    """Parametres du modele de composition.

    Attributs
    ----------
    nb_types:
        nombre de types d'enregistrement (la cardinalite de la loi generique).
    nb_valeurs:
        nombre de charges possibles.
    periodicite:
        une position sur `periodicite` est irreguliere : le type y suit la loi
        generique au lieu de la structure propre au document. `periodicite = 1`
        rend toute position irreguliere (structure sans effet),
        `periodicite = 3` laisse les deux tiers des positions structurees.
    etendue:
        etendue (en valeurs de charge) de la gaussienne de chaque type.
    graine:
        graine du generateur pseudo-aleatoire ; deux modeles de meme graine
        donnent exactement le meme corpus.
    """

    nb_types: int = 8
    nb_valeurs: int = 16
    periodicite: int = 3
    etendue: float = 1.8
    graine: int = 20261230

    @property
    def nb_bits_type(self) -> int:
        """Bits pour un type (une position de la table apprise)."""
        return max(1, int(math.ceil(math.log2(max(2, self.nb_types)))))

    @property
    def nb_bits_permutation(self) -> int:
        """Bits pour la permutation des types propre a un document."""
        return max(1, int(math.ceil(math.log2(math.factorial(self.nb_types)))))

    @property
    def nb_bits_phase(self) -> int:
        """Bits pour la phase de la structure propre a un document."""
        return self.nb_bits_type

    @property
    def nb_bits_description(self) -> int:
        """Bits de description du programme, une fois pour tout le corpus.

        Le programme est la regle `c(t) = (7 t + 3 t^2) mod K` appliquee a la
        permutation et a la phase du document, plus la convention qui dit
        qu'une position est irreguliere quand `t mod periodicite = 0`. Sa
        description porte : `K` (3 bits), la multiplicite 7 (4 bits), le
        decalage 3 (4 bits), la periodicite (2 bits) et la convention de
        position irreguliere (3 bits).
        """
        bits_k = self.nb_bits_type
        bits_multiplicite = 4
        bits_decalage = 4
        bits_periodicite = max(1, int(math.ceil(np.log2(max(2, self.periodicite)))))
        bits_convention = 3
        return bits_k + bits_multiplicite + bits_decalage + bits_periodicite + bits_convention


def bits_choix(nb_elements: int, plafonds: bool = True) -> float:
    """Cout pour designer un element parmi `nb_elements` possibilites.

    `plafonds = True` : longueurs entieres (plafond de `log2`), la convention
    declaree du module. `plafonds = False` : longueur ideale (`log2`), qui
    autorise des codes non entiers.
    """
    if nb_elements <= 1:
        return 0.0
    exact = math.log2(nb_elements)
    return float(math.ceil(exact)) if plafonds else exact


def bits_alphabet(alphabet: int, nb_types: int, plafonds: bool = True) -> float:
    """Cout pour designer l'ensemble des types utilises par un document.

    L'ensemble est choisi parmi les `C(K, A)` sous-ensembles possibles.
    """
    return bits_choix(math.comb(nb_types, alphabet), plafonds)


def bits_type_dans_alphabet(alphabet: int, plafonds: bool = True) -> float:
    """Cout d'un type pris dans un alphabet donne."""
    return bits_choix(alphabet, plafonds)


def bits_table_alphabet(
    alphabets: Tuple[int, ...],
    nb_types: int,
    nb_positions: int,
    plafonds: bool = True,
) -> float:
    """Cout d'une table qui apprend l'alphabet de chaque document.

    L'apprenant note d'abord quels types le document utilise sur ses positions
    regulieres, puis code chaque position reguliere dans cet alphabet. La
    table *plate* correspond au cas `alphabet = nb_types` pour tous les
    documents : elle n'est donc jamais moins chere.
    """
    total = 0.0
    for alphabet in alphabets:
        total += bits_alphabet(alphabet, nb_types, plafonds)
        total += nb_positions * bits_type_dans_alphabet(alphabet, plafonds)
    return float(total)


def bits_recette(modele: "Modele", nb_documents: int, plafonds: bool = True) -> float:
    """Cout de la description de la structure par la recette.

    `plafonds = True` : la convention declaree du module (programme une fois,
    puis permutation + phase par document). `plafonds = False` : longueurs
    ideales -- la phase y est absorbee par la permutation (les deux parametres
    ne decrivent qu'une seule permutation effective), et le cout par document
    tombe a `log2(K!)`.
    """
    if plafonds:
        return float(
            modele.nb_bits_description
            + nb_documents * (modele.nb_bits_permutation + modele.nb_bits_phase)
        )
    partages = 2 * math.log2(modele.nb_types) + math.log2(modele.periodicite)
    return float(partages + nb_documents * math.log2(math.factorial(modele.nb_types)))


@dataclass(frozen=True)
class Lois:
    """Lois de la source : types generiques et charges conditionnelles."""

    transitions: np.ndarray
    charges: np.ndarray


@dataclass(frozen=True)
class Corpus:
    """Corpus genere : une permutation et une phase par document, puis types et charges."""

    permutations: np.ndarray
    phases: np.ndarray
    types: np.ndarray
    charges: np.ndarray

    @property
    def nb_documents(self) -> int:
        return int(self.types.shape[0])

    @property
    def nb_enregistrements(self) -> int:
        return int(self.types.shape[1])


@dataclass(frozen=True)
class Comptabilisation:
    """Bits comptes pour une echelle donnee (nombre d'enregistrements par document).

    `bits_structure_apprenant` est la table plate (un type de `log2(K)` bits par
    position reguliere) ; `bits_structure_apprenant_alphabet` est la table qui
    apprend d'abord l'alphabet de chaque document. `alphabets` donne, par
    document, le nombre de types utilises sur les positions regulieres.
    """

    nb_enregistrements: int
    nb_documents: int
    bits_structure_apprenant: float
    bits_structure_recette: float
    bits_types_irreguliers: float
    bits_charges: float
    bits_total_apprenant: float
    bits_total_recette: float
    bits_structure_apprenant_alphabet: float = 0.0
    bits_total_apprenant_alphabet: float = 0.0
    alphabets: Tuple[int, ...] = ()

    @property
    def gain(self) -> float:
        """Bits gagnes par la recette sur le corpus entier (table plate)."""
        return self.bits_total_apprenant - self.bits_total_recette

    @property
    def gain_par_document(self) -> float:
        """Bits gagnes par la recette, par document (table plate)."""
        return self.gain / self.nb_documents

    @property
    def gain_alphabet(self) -> float:
        """Bits gagnes par la recette sur le corpus entier (table a alphabet)."""
        return self.bits_total_apprenant_alphabet - self.bits_total_recette

    @property
    def gain_alphabet_par_document(self) -> float:
        """Bits gagnes par la recette, par document (table a alphabet)."""
        return self.gain_alphabet / self.nb_documents


@dataclass(frozen=True)
class Mesures:
    """Resultat complet : predicteurs, comptabilisations, echelle."""

    comptabilisations: List[Comptabilisation]
    entropie_charges_source: float
    entropie_charges_sans_type_fenetre_1: float
    entropie_charges_sans_type_fenetre_3: float
    entropie_charges_melange: float
    entropie_charges_avec_type: float
    entropie_charges_controle_negatif: float
    entropie_types_generique: float
    echelle_rentabilite: Optional[int]
    bits_par_enregistrement_apprenant: float
    bits_par_enregistrement_recette: float
    echelle_rentabilite_alphabet: Optional[int] = None
    bits_par_enregistrement_apprenant_alphabet: float = 0.0


def generer_lois(modele: Modele) -> Lois:
    """Genere les lois de la source a partir de la graine du modele.

    Les transitions de type sont un melange aleatoire (loi generique). Les
    charges suivent, pour chaque type, une gaussienne tronquee centree sur une
    position propre au type : la charge porte donc de l'information sur le
    type, mais une information partielle.
    """
    rng = np.random.default_rng(modele.graine)
    transitions = rng.random((modele.nb_types, modele.nb_types)) + 0.05
    transitions /= transitions.sum(axis=1, keepdims=True)
    centres = (np.arange(modele.nb_types) + 0.5) * modele.nb_valeurs / modele.nb_types
    valeurs = np.arange(modele.nb_valeurs, dtype=np.float64)
    poids = np.exp(-((valeurs[None, :] - centres[:, None]) ** 2) / (2 * modele.etendue**2))
    poids /= poids.sum(axis=1, keepdims=True)
    return Lois(transitions=transitions, charges=poids)


def _tirer(probabilites: np.ndarray, uniformes: np.ndarray) -> np.ndarray:
    """Tire un indice par ligne selon des lignes de probabilite (inverse CDF)."""
    cumul = probabilites.cumsum(axis=1)
    return (uniformes[:, None] >= cumul).sum(axis=1)


def generer_corpus(modele: Modele, lois: Lois, nb_documents: int, nb_enregistrements: int) -> Corpus:
    """Genere le corpus : une permutation et une phase par document, puis types et charges.

    Sur une position reguliere, le type est `permutation[(phase + c(t)) mod K]`
    avec `c(t) = (7 t + 3 t^2) mod K` ; sur une position irreguliere, il suit
    la loi generique de Markov, conditionnee par le type precedent.
    """
    rng = np.random.default_rng(modele.graine + 1)
    permutations = np.zeros((nb_documents, modele.nb_types), dtype=np.int64)
    phases = rng.integers(0, modele.nb_types, size=nb_documents)
    for d in range(nb_documents):
        permutations[d] = rng.permutation(modele.nb_types)
    types = np.zeros((nb_documents, nb_enregistrements), dtype=np.int64)
    charges = np.zeros((nb_documents, nb_enregistrements), dtype=np.int64)
    for t in range(nb_enregistrements):
        if t % modele.periodicite == 0:
            if t == 0:
                lignes = np.tile(lois.transitions.mean(axis=0), (nb_documents, 1))
            else:
                lignes = lois.transitions[types[:, t - 1]]
            types[:, t] = _tirer(lignes, rng.random(nb_documents))
        else:
            base = (phases + 7 * t + 3 * t * t) % modele.nb_types
            types[:, t] = permutations[np.arange(nb_documents), base]
        charges[:, t] = _tirer(lois.charges[types[:, t]], rng.random(nb_documents))
    return Corpus(permutations=permutations, phases=phases, types=types, charges=charges)


def loi_types_generique(corpus: Corpus, modele: Modele) -> Tuple[np.ndarray, np.ndarray]:
    """Estime la loi generique des types (Markov d'ordre 1) sur un corpus.

    L'estimation est faite sur l'ensemble du corpus fourni : l'appelant doit
    donc passer la partie d'entrainement seulement. Le lissage de Laplace evite
    une proba nulle sur une transition jamais observee.
    """
    transitions = np.full((modele.nb_types, modele.nb_types), 1.0)
    init = np.ones(modele.nb_types)
    for d in range(corpus.nb_documents):
        init[int(corpus.types[d, 0])] += 1.0
        for t in range(1, corpus.nb_enregistrements):
            transitions[int(corpus.types[d, t - 1]), int(corpus.types[d, t])] += 1.0
    transitions /= transitions.sum(axis=1, keepdims=True)
    init /= init.sum()
    return transitions, init


class PredicteurCharge:
    """Predicteur de charge : regression logistique (softmax) lineaire.

    Le predicteur est un reseau de neurones d'une couche, entraine par descente
    de gradient sur l'entropie croisee, avec regularisation L2. Les entrees
    sont des vecteurs one-hot concatenes (type, charges precedentes) pour la
    version typee, (charges precedentes) pour la version non typee.
    """

    def __init__(self, nb_features: int, nb_valeurs: int, graine: int = 7) -> None:
        self.nb_features = nb_features
        self.nb_valeurs = nb_valeurs
        rng = np.random.default_rng(graine)
        self.poids = rng.normal(0.0, 0.01, size=(nb_features, nb_valeurs))
        self.biais = np.zeros(nb_valeurs)

    def _logits(self, entrees: np.ndarray) -> np.ndarray:
        return entrees @ self.poids + self.biais

    def entrainer(
        self,
        entrees: np.ndarray,
        cibles: np.ndarray,
        epoques: int = 300,
        taux: float = 1.0,
        regularisation: float = 1e-4,
    ) -> None:
        """Entraine le predicteur par descente de gradient (lot complet).

        Le taux decroit geometriquement : les premiers pas convergent, les
        derniers affinent sans faire osciller les poids.
        """
        n = entrees.shape[0]
        un = np.eye(self.nb_valeurs)[cibles]
        taux_courant = taux
        for _ in range(epoques):
            logits = self._logits(entrees)
            logits -= logits.max(axis=1, keepdims=True)
            probs = np.exp(logits)
            probs /= probs.sum(axis=1, keepdims=True)
            ecart = probs - un
            self.poids -= taux_courant * (entrees.T @ ecart / n + regularisation * self.poids)
            self.biais -= taux_courant * ecart.mean(axis=0)
            taux_courant *= 0.995

    def log_proba(self, entrees: np.ndarray) -> np.ndarray:
        """Log-probabilite de chaque classe, en base 2."""
        logits = self._logits(entrees)
        logits -= logits.max(axis=1, keepdims=True)
        probs = np.exp(logits)
        probs /= probs.sum(axis=1, keepdims=True)
        return np.log2(np.maximum(probs, 1e-300))

    def entropie_croisee(self, entrees: np.ndarray, cibles: np.ndarray) -> float:
        """Entropie croisee moyenne, en bits par enregistrement."""
        logs = self.log_proba(entrees)
        return float(-logs[np.arange(entrees.shape[0]), cibles].mean())


class PredicteurMelange:
    """Predicteur empirique sans type : il deduit lui-meme le type.

    Sans la recette, un encodeur peut deviner la structure : la charge
    precedente donne une probabilite sur le type qui l'a produite. Ce
    predicteur -- melange empirique, sans reseau de neurones -- fait cette
    inference et melange les lois conditionnelles de charge. C'est la
    reference honnete pour le gain du type : sans elle, on mesurerait le type
    contre un encodeur volontairement faible.
    """

    def __init__(self, modele: Modele) -> None:
        self.modele = modele
        self.type_par_precedente = np.ones((modele.nb_valeurs + 1, modele.nb_types))
        self.charge_par_type = np.ones((modele.nb_types, modele.nb_valeurs))
        self.types_initiaux = np.ones(modele.nb_types)

    def ajuster(self, corpus: Corpus) -> None:
        """Estime les tables du melange sur le corpus d'entrainement."""
        for d in range(corpus.nb_documents):
            self.types_initiaux[int(corpus.types[d, 0])] += 1.0
            for t in range(corpus.nb_enregistrements):
                type_t = int(corpus.types[d, t])
                self.charge_par_type[type_t, int(corpus.charges[d, t])] += 1.0
                if t >= 1:
                    self.type_par_precedente[int(corpus.charges[d, t - 1]), type_t] += 1.0
        self.types_initiaux /= self.types_initiaux.sum()
        self.type_par_precedente /= self.type_par_precedente.sum(axis=1, keepdims=True)
        self.charge_par_type /= self.charge_par_type.sum(axis=1, keepdims=True)

    def entropie_croisee(self, corpus: Corpus) -> float:
        """Entropie croisee moyenne sur un corpus, en bits par enregistrement."""
        return self.entropie_croisee_prefixe(corpus, corpus.nb_enregistrements)

    def entropie_croisee_prefixe(self, corpus: Corpus, nb_enregistrements: int) -> float:
        """Entropie croisee sur les `nb_enregistrements` premiers enregistrements.

        Le calcul est vectorise : pour chaque enregistrement, la loi predictive
        est le melange des lois de charge, pondere par la probabilite du type
        deduite de la charge precedente.
        """
        charges = corpus.charges[:, :nb_enregistrements]
        bits = 0.0
        n = 0
        loi_initiale = self.types_initiaux @ self.charge_par_type
        bits -= float(np.log2(np.maximum(loi_initiale[charges[:, 0]], 1e-300)).sum())
        n += charges.shape[0]
        if nb_enregistrements > 1:
            precedentes = charges[:, :-1].ravel()
            courantes = charges[:, 1:].ravel()
            poids = self.type_par_precedente[precedentes]
            lois = poids @ self.charge_par_type
            bits -= float(
                np.log2(np.maximum(lois[np.arange(lois.shape[0]), courantes], 1e-300)).sum()
            )
            n += courantes.size
        return bits / n


def construire_entrees(
    types: np.ndarray,
    charges: np.ndarray,
    modele: Modele,
    avec_type: bool,
    fenetre: int = 1,
) -> np.ndarray:
    """Construit la matrice d'entrees du predicteur.

    La premiere charge d'un document n'a pas de precedente : la charge
    precedente prend alors l'indice `nb_valeurs`, une categorie reservee. La
    fenetre donne le nombre de charges precedentes utilisees.
    """
    n_doc, n_enr = types.shape
    morceaux: List[np.ndarray] = []
    if avec_type:
        morceaux.append(np.eye(modele.nb_types)[types])
    for decalage in range(1, fenetre + 1):
        precedente = np.full((n_doc, n_enr), modele.nb_valeurs, dtype=np.int64)
        if decalage <= n_enr - 1:
            precedente[:, decalage:] = charges[:, : n_enr - decalage]
        morceaux.append(np.eye(modele.nb_valeurs + 1)[precedente])
    entrees = np.concatenate([m.reshape(-1, m.shape[-1]) for m in morceaux], axis=1)
    return entrees


def _bits_types_irreguliers(
    types: np.ndarray,
    transitions: np.ndarray,
    init: np.ndarray,
    positions_irregulieres: np.ndarray,
) -> float:
    """Bits de typage des positions irregulieres (loi generique) et du premier type."""
    bits = 0.0
    for d in range(types.shape[0]):
        bits -= float(np.log2(init[int(types[d, 0])]))
        for t in range(1, types.shape[1]):
            if not positions_irregulieres[t]:
                continue
            bits -= float(np.log2(transitions[int(types[d, t - 1]), int(types[d, t])]))
    return bits


def _entropie_charges_source(lois: Lois, corpus: Corpus) -> float:
    """Entropie des charges sous la vraie loi conditionnelle (bits par enregistrement)."""
    total = 0.0
    n = 0
    for d in range(corpus.nb_documents):
        for t in range(corpus.nb_enregistrements):
            type_t = int(corpus.types[d, t])
            charge_t = int(corpus.charges[d, t])
            total -= float(np.log2(lois.charges[type_t, charge_t]))
            n += 1
    return total / n


def mesurer(
    modele: Modele,
    nb_documents: int = 64,
    nb_enregistrements: int = 512,
    echantillons: Tuple[int, ...] = (2, 4, 8, 16, 32, 64, 128, 256, 512),
) -> Mesures:
    """Mesure la composition sur un corpus et rend les comptes en bits.

    Le corpus est genere une seule fois a la taille maximale ; chaque
    echantillon `R` est une lecture des `R` premiers enregistrements de
    chaque document. Les predicteurs sont entraines sur la moitie des
    documents et evalues sur l'autre moitie.
    """
    lois = generer_lois(modele)
    corpus = generer_corpus(modele, lois, nb_documents, nb_enregistrements)
    coupe = nb_documents // 2
    entrainement = Corpus(
        permutations=corpus.permutations[:coupe],
        phases=corpus.phases[:coupe],
        types=corpus.types[:coupe],
        charges=corpus.charges[:coupe],
    )
    evaluation = Corpus(
        permutations=corpus.permutations[coupe:],
        phases=corpus.phases[coupe:],
        types=corpus.types[coupe:],
        charges=corpus.charges[coupe:],
    )

    transitions, init = loi_types_generique(entrainement, modele)

    x_fenetre_1 = construire_entrees(entrainement.types, entrainement.charges, modele, False, 1)
    x_fenetre_3 = construire_entrees(entrainement.types, entrainement.charges, modele, False, 3)
    x_avec_type = construire_entrees(entrainement.types, entrainement.charges, modele, True, 3)
    y = entrainement.charges.reshape(-1)

    predicteur_fenetre_1 = PredicteurCharge(x_fenetre_1.shape[1], modele.nb_valeurs)
    predicteur_fenetre_1.entrainer(x_fenetre_1, y)
    predicteur_fenetre_3 = PredicteurCharge(x_fenetre_3.shape[1], modele.nb_valeurs)
    predicteur_fenetre_3.entrainer(x_fenetre_3, y)
    predicteur_avec_type = PredicteurCharge(x_avec_type.shape[1], modele.nb_valeurs)
    predicteur_avec_type.entrainer(x_avec_type, y)

    melange = np.random.default_rng(modele.graine + 2).permutation(y)
    predicteur_negatif = PredicteurCharge(x_fenetre_3.shape[1], modele.nb_valeurs)
    predicteur_negatif.entrainer(x_fenetre_3, melange)

    predicteur_melange = PredicteurMelange(modele)
    predicteur_melange.ajuster(entrainement)

    comptabilisations: List[Comptabilisation] = []
    for r in echantillons:
        if r > nb_enregistrements:
            continue
        types_eval = evaluation.types[:, :r]
        charges_eval = evaluation.charges[:, :r]
        positions_irregulieres = np.array(
            [t % modele.periodicite == 0 for t in range(r)], dtype=bool
        )
        nb_regulieres = int((~positions_irregulieres).sum())

        x_eval_avec_type = construire_entrees(types_eval, charges_eval, modele, True, 3)
        cibles_eval = charges_eval.reshape(-1)
        entropie_charges = predicteur_avec_type.entropie_croisee(x_eval_avec_type, cibles_eval)
        bits_charges = entropie_charges * x_eval_avec_type.shape[0]

        bits_irreguliers = _bits_types_irreguliers(
            types_eval, transitions, init, positions_irregulieres
        )

        n_doc = evaluation.nb_documents
        bits_structure_apprenant = float(n_doc * nb_regulieres * modele.nb_bits_type)
        bits_structure_recette = bits_recette(modele, n_doc)

        alphabets = tuple(
            int(len(np.unique(types_eval[d, ~positions_irregulieres]))) for d in range(n_doc)
        )
        bits_structure_alphabet = bits_table_alphabet(alphabets, modele.nb_types, nb_regulieres)

        total_apprenant = bits_structure_apprenant + bits_irreguliers + bits_charges
        total_alphabet = bits_structure_alphabet + bits_irreguliers + bits_charges
        total_recette = bits_structure_recette + bits_irreguliers + bits_charges

        comptabilisations.append(
            Comptabilisation(
                nb_enregistrements=r,
                nb_documents=n_doc,
                bits_structure_apprenant=bits_structure_apprenant,
                bits_structure_recette=bits_structure_recette,
                bits_types_irreguliers=bits_irreguliers,
                bits_charges=bits_charges,
                bits_total_apprenant=total_apprenant,
                bits_total_recette=total_recette,
                bits_structure_apprenant_alphabet=bits_structure_alphabet,
                bits_total_apprenant_alphabet=total_alphabet,
                alphabets=alphabets,
            )
        )

    entropie_source = _entropie_charges_source(lois, evaluation)
    entropie_fenetre_1 = predicteur_fenetre_1.entropie_croisee(
        construire_entrees(evaluation.types, evaluation.charges, modele, False, 1),
        evaluation.charges.reshape(-1),
    )
    entropie_fenetre_3 = predicteur_fenetre_3.entropie_croisee(
        construire_entrees(evaluation.types, evaluation.charges, modele, False, 3),
        evaluation.charges.reshape(-1),
    )
    entropie_melange = predicteur_melange.entropie_croisee(evaluation)
    entropie_avec_type = predicteur_avec_type.entropie_croisee(
        construire_entrees(evaluation.types, evaluation.charges, modele, True, 3),
        evaluation.charges.reshape(-1),
    )
    entropie_negatif = predicteur_negatif.entropie_croisee(
        construire_entrees(evaluation.types, evaluation.charges, modele, False, 3),
        evaluation.charges.reshape(-1),
    )

    bits_types_moyens = [
        c.bits_types_irreguliers / (evaluation.nb_documents * c.nb_enregistrements)
        for c in comptabilisations
    ]
    entropie_types = float(np.mean(bits_types_moyens))

    echelle = None
    for c in comptabilisations:
        if c.gain > 0:
            echelle = c.nb_enregistrements
            break

    echelle_alphabet = None
    for c in comptabilisations:
        if c.gain_alphabet > 0:
            echelle_alphabet = c.nb_enregistrements
            break

    dernier = comptabilisations[-1]
    n_final = evaluation.nb_documents * dernier.nb_enregistrements
    return Mesures(
        comptabilisations=comptabilisations,
        entropie_charges_source=entropie_source,
        entropie_charges_sans_type_fenetre_1=entropie_fenetre_1,
        entropie_charges_sans_type_fenetre_3=entropie_fenetre_3,
        entropie_charges_melange=entropie_melange,
        entropie_charges_avec_type=entropie_avec_type,
        entropie_charges_controle_negatif=entropie_negatif,
        entropie_types_generique=entropie_types,
        echelle_rentabilite=echelle,
        bits_par_enregistrement_apprenant=dernier.bits_total_apprenant / n_final,
        bits_par_enregistrement_recette=dernier.bits_total_recette / n_final,
        echelle_rentabilite_alphabet=echelle_alphabet,
        bits_par_enregistrement_apprenant_alphabet=(
            dernier.bits_total_apprenant_alphabet / n_final
        ),
    )


def tableau_mesures(mesures: Mesures) -> List[Dict[str, float]]:
    """Rend les comptabilisations sous forme de lignes de tableau."""
    lignes: List[Dict[str, float]] = []
    for c in mesures.comptabilisations:
        lignes.append(
            {
                "enregistrements": float(c.nb_enregistrements),
                "bits_apprenant": c.bits_total_apprenant,
                "bits_apprenant_alphabet": c.bits_total_apprenant_alphabet,
                "bits_recette": c.bits_total_recette,
                "gain": c.gain,
                "gain_par_document": c.gain_par_document,
                "gain_alphabet_par_document": c.gain_alphabet_par_document,
            }
        )
    return lignes


def main() -> None:  # pragma: no cover - point d'entree manuel
    """Affiche le tableau de mesures pour le modele par defaut."""
    modele = Modele()
    mesures = mesurer(modele)
    print(f"modele : K={modele.nb_types} V={modele.nb_valeurs} periodicite={modele.periodicite}")
    print(f"programme (bits, une fois)      : {modele.nb_bits_description}")
    print(f"permutation + phase (bits/doc)   : {modele.nb_bits_permutation + modele.nb_bits_phase}")
    print(f"table apprise (bits/position)    : {modele.nb_bits_type}")
    print(f"entropie des charges (loi vraie) : {mesures.entropie_charges_source:.4f} bits")
    print(f"entropie croisee sans type, f. 1 : {mesures.entropie_charges_sans_type_fenetre_1:.4f} bits")
    print(f"entropie croisee sans type, f. 3 : {mesures.entropie_charges_sans_type_fenetre_3:.4f} bits")
    print(f"entropie croisee, melange        : {mesures.entropie_charges_melange:.4f} bits")
    print(f"entropie croisee avec type       : {mesures.entropie_charges_avec_type:.4f} bits")
    print(f"controle negatif                 : {mesures.entropie_charges_controle_negatif:.4f} bits")
    print(f"typage irregulier                : {mesures.entropie_types_generique:.4f} bits")
    print(f"echelle de rentabilite (table plate)    : {mesures.echelle_rentabilite}")
    print(f"echelle de rentabilite (table alphabet) : {mesures.echelle_rentabilite_alphabet}")
    print()
    print(
        "| enregistrements | alphabet | bits table plate | bits table alphabet "
        "| bits recette | gain/doc plate | gain/doc alphabet |"
    )
    print("|---|---|---|---|---|---|---|")
    for c in mesures.comptabilisations:
        print(
            f"| {c.nb_enregistrements} | {sorted(set(c.alphabets))} "
            f"| {c.bits_total_apprenant:.0f} | {c.bits_total_apprenant_alphabet:.0f} "
            f"| {c.bits_total_recette:.0f} | {c.gain_par_document:.1f} "
            f"| {c.gain_alphabet_par_document:.1f} |"
        )


if __name__ == "__main__":  # pragma: no cover
    main()
