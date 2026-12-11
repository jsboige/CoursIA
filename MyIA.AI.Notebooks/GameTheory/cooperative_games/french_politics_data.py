"""Coalition de gauche 2024 : valeurs de coalition fondees sur les resultats officiels.

Ce module est le **cote donnees** de l'annexe B de ``GameTheory-15`` : la ou
``french_politics`` (modele **estime**) attribue des sieges a une coalition a
partir de facteurs de synergie choisis a la main, ce module attribue des sieges
a une coalition a partir des **resultats officiels** des legislatives 2024.

Il consomme les **agregats** produits par
``scripts/notebook_tools/build_french_politics_dataset.py`` (source unique des
donnees, avec la grille officielle et la lecture des fichiers dans
``scripts/notebook_tools/french_politics_officiel.py``) :

- ``data/french_politics_2024/elections_2024.csv`` : une ligne par
  circonscription (voix par bloc aux deux tours, force propre de chaque parti
  du NFP, meilleurs adversaires, scores europeens des quatre listes du NFP) ;
- ``data/french_politics_2024/transfert_ecologique.json`` : diagnostic du
  report T1 -> T2 estime par inference ecologique.

Trois difficultes sont traitees explicitement, parce qu'elles invalident une
approche naive :

1. **Le NFP etait une liste unique.** Les resultats officiels ne separent pas
   LFI, PS, EELV et PCF : ils etaient sur une liste commune (nuance ``UG``). La
   force propre de chaque parti n'est observee qu'aux **europeennes 2024**, ou
   ces quatre partis avaient des listes separees ; on la **projette** donc sur
   les circonscriptions au prorata des scores europeens locaux.

2. **Le report entre blocs n'est pas identifie.** Les marges observees donnent
   deux equations pour quatre flux de report ; l'abstention, elle, n'est pas
   observable. On ne pretend donc pas a un point : le modele travaille avec une
   **fourchette** sur la part des votants du NFP qui restent au NFP au second
   tour, et les valeurs de Shapley en sont des **intervalles**.

3. **Les abstention differentielle rend le point estimateur caduc.** L'estimateur
   symetrique de Goodman sort de l'intervalle [0, 1] sur les donnees reelles :
   la part du NFP baisse plus que ne le permettrait « aucun report ». C'est un
   resultat, pas une erreur de calcul ; il est reporte tel quel.
"""

from __future__ import annotations

import csv
import json
from dataclasses import dataclass
from pathlib import Path
from typing import Dict, FrozenSet, Iterable, List, Mapping, Optional, Sequence, Tuple

from .coalition_games import CoalitionGame
from .shapley import shapley_value_exact

#: Les quatre partis du Nouveau Front populaire, dans l'ordre d'usage.
PARTIS: Tuple[str, ...] = ("LFI", "PS", "EELV", "PCF")

#: Dossier des donnees derivees (relatif a la racine de la serie).
DOSSIER_DONNEES = Path(__file__).resolve().parents[1] / "data" / "french_politics_2024"


@dataclass(frozen=True)
class Circonscription:
    """Une circonscription legislative : les agregats des deux tours."""

    code: str
    departement: str
    t1_exprimes: int
    t1_gauche: int
    t1_nfp: int
    t1_nfp_identifiable: bool
    t1_gauche_hors_nfp: int
    t1_partis: Mapping[str, int]
    t1_non_gauche: int
    t1_meilleur_hors_nfp: int
    t1_elu_gauche: int
    t1_elu_nfp: int
    t2_presents: int
    t2_exprimes: int
    t2_gauche: int
    t2_gauche_hors_nfp: int
    t2_meilleur_non_gauche: int
    t2_candidat_nfp: int
    t2_meilleur_adverse: int
    t2_elu_gauche: int
    t2_elu_nfp: int
    eu_exprimes: int
    eu_partis: Mapping[str, int]

    @property
    def liste_commune(self) -> int:
        """Voix de la liste commune du NFP (nuance ``UG``) au premier tour.

        C'est le bloc de voix que les resultats officiels **ne ventilent pas**
        entre LFI, PS, EELV et PCF : sa repartition est une projection, faite
        ci-dessous a partir des scores europeens.
        """
        return self.t1_nfp - sum(self.t1_partis.values())

    @property
    def votes_nfp_t2(self) -> int:
        """Voix du candidat du NFP au second tour (mesurees).

        C'est la voix du **candidat** du NFP (la liste commune ``UG``, ou le
        candidat d'un parti du NFP présente seul) -- pas la somme des voix de
        gauche : un dissident du NFP qui se présente séparément est un
        **adversaire**, il ne renforce pas le candidat du NFP.
        """
        return self.t2_candidat_nfp

    @property
    def siege_officiel_nfp(self) -> bool:
        """Le NFP a-t-il effectivement obtenu le siège de cette circonscription ?

        Aux circonscriptions sans second tour, le siège va au premier tour.
        """
        if self.t2_presents:
            return self.t2_elu_nfp > 0
        return self.t1_elu_nfp > 0

    @property
    def participation(self) -> float:
        """Rapport des exprimes du second tour a ceux du premier tour."""
        if self.t1_exprimes <= 0:
            return 0.0
        return self.t2_exprimes / self.t1_exprimes

    def parts_europeennes(self) -> Dict[str, float]:
        """Part europeenne locale de chaque parti du NFP.

        Ce sont les seules donnees ou la force propre de LFI, PS, EELV et PCF
        est observable : aux europeennes, ces quatre partis avaient des listes
        separees, la legislative les ayant fondus en une liste unique.
        """
        total = sum(self.eu_partis.values())
        if total <= 0:
            return {parti: 1.0 / len(PARTIS) for parti in PARTIS}
        return {parti: self.eu_partis.get(parti, 0) / total for parti in PARTIS}

    def force_parti(self, parti: str) -> float:
        """Force T1 d'un parti : mesuree si il est seul, projetee sinon.

        Quand le NFP presentait sa liste commune, la force de chaque parti est
        la part europeenne locale appliquee aux voix de la liste commune.
        Quand un parti presentait seul (nuance ``FI``, ``SOC``, ``VEC``,
        ``COM`` ou ``RDG``), sa force est **mesuree** et remplace la
        projection : les deux situations ne se recouvrent pas.
        """
        if parti not in PARTIS:
            raise ValueError(f"parti inconnu : {parti}")
        return self.t1_partis.get(parti, 0) + self.liste_commune * self.parts_europeennes()[parti]

    def force_coalition(self, coalition: Iterable[str]) -> float:
        """Force T1 d'une coalition de partis du NFP."""
        return sum(self.force_parti(parti) for parti in coalition)

    def bornes_part_restee(self) -> Tuple[float, float]:
        """Fourchette de la part des votants du NFP restes au NFP au T2.

        Notons ``rho`` la participation au second tour, ``n1`` les voix du NFP
        au premier tour, ``n2`` ses votes au second tour (mesures), ``r1`` les
        voix de l'autre bloc au premier tour.

        - au plus ``rho * n1`` votants du NFP atteignent le second tour, et au
          plus ``n2`` votes du NFP y sont exprimes : la part restee est au plus
          ``min(1, n2 / (rho * n1))`` ;
        - au plus ``rho * r1`` votants de l'autre bloc atteignent le second
          tour, ils peuvent tous basculer a gauche : au moins
          ``n2 - rho * r1`` votes du NFP viennent donc de ses propres votants,
          soit au moins ``max(0, n2 - rho * r1) / (rho * n1)``.

        Ces bornes sont **encadres**, pas des estimations : ce qui n'est pas
        identifie (la repartition entre « NFP vers droite » et « droite vers
        NFP ») reste entre elles.
        """
        if self.t2_presents == 0 or self.t1_nfp <= 0:
            return (0.0, 0.0)
        rho = self.participation
        survivants = rho * self.t1_nfp
        if survivants <= 0:
            return (0.0, 0.0)
        bas = max(0.0, (self.votes_nfp_t2 - rho * self.t1_non_gauche) / survivants)
        haut = min(1.0, self.votes_nfp_t2 / survivants)
        if bas > haut:
            bas = haut
        return (bas, haut)


@dataclass(frozen=True)
class Donnees2024:
    """Agregats officiels des legislatives 2024 et diagnostic du report T1 -> T2."""

    circonscriptions: Tuple[Circonscription, ...]
    transfert_net: float
    transfert_net_part: float
    transfert_net_ic95: Tuple[float, float]
    part_nfp_t1: float
    part_nfp_t2: float
    participation: float
    bornes_goodman: Tuple[float, float]
    sawtooth: Optional[float]
    sawtooth_dans_intervalle: bool
    limites: Tuple[str, ...]
    transfert_net_hors_corse: Optional[float] = None
    transfert_net_part_hors_corse: Optional[float] = None
    transfert_net_ic95_hors_corse: Optional[Tuple[float, float]] = None

    def par_code(self) -> Dict[str, Circonscription]:
        """Index des circonscriptions par code."""
        return {circonscription.code: circonscription for circonscription in self.circonscriptions}

    @property
    def sieges_nfp_officiels(self) -> int:
        """Sieges effectivement occupes par le NFP (mesure officielle).

        Le compte additionne les sieges du second tour et ceux des
        circonscriptions eleues des le premier tour.
        """
        return sum(1 for circonscription in self.circonscriptions if circonscription.siege_officiel_nfp)

    @property
    def sieges_gauche_electes(self) -> int:
        """Sieges occupes par un candidat de gauche, quel qu'il soit (mesure)."""
        return sum(
            (circonscription.t2_elu_gauche if circonscription.t2_presents else circonscription.t1_elu_gauche)
            for circonscription in self.circonscriptions
        )

    @property
    def sieges_nfp_measured(self) -> int:
        """Nombre de sieges occupes par un candidat de gauche au second tour."""
        return sum(circonscription.t2_elu_gauche for circonscription in self.circonscriptions)


def _lire_csv(chemin: Path) -> List[Dict[str, str]]:
    """Lit le CSV d'agregats (separateur virgule, ecrit par le generateur)."""
    with open(chemin, "r", encoding="utf-8", newline="") as handle:
        return [dict(ligne) for ligne in csv.DictReader(handle)]


def charger(dossier: Optional[Path] = None) -> Donnees2024:
    """Charge les agregats derives des legislatives 2024.

    Parameters
    ----------
    dossier:
        Dossier contenant ``elections_2024.csv`` et ``transfert_ecologique.json``.
        Par defaut, le dossier de donnees de la serie.
    """
    racine = Path(dossier) if dossier is not None else DOSSIER_DONNEES
    lignes = _lire_csv(racine / "elections_2024.csv")
    with open(racine / "transfert_ecologique.json", "r", encoding="utf-8") as handle:
        diagnostic = json.load(handle)

    circonscriptions = tuple(
        Circonscription(
            code=ligne["code_circonscription"],
            departement=ligne["code_departement"],
            t1_exprimes=int(ligne["t1_exprimes"]),
            t1_gauche=int(ligne["t1_gauche"]),
            t1_nfp=int(ligne["t1_nfp"]),
            t1_nfp_identifiable=bool(int(ligne["t1_nfp_identifiable"])),
            t1_gauche_hors_nfp=int(ligne["t1_gauche_hors_nfp"]),
            t1_partis={parti: int(ligne[f"t1_{parti.lower()}"]) for parti in PARTIS},
            t1_non_gauche=int(ligne["t1_non_gauche"]),
            t1_meilleur_hors_nfp=int(ligne["t1_meilleur_hors_nfp"]),
            t1_elu_gauche=int(ligne["t1_elu_gauche"]),
            t1_elu_nfp=int(ligne["t1_elu_nfp"]),
            t2_presents=int(ligne["t2_presents"]),
            t2_exprimes=int(ligne["t2_exprimes"]),
            t2_gauche=int(ligne["t2_gauche"]),
            t2_gauche_hors_nfp=int(ligne["t2_gauche_hors_nfp"]),
            t2_meilleur_non_gauche=int(ligne["t2_meilleur_non_gauche"]),
            t2_candidat_nfp=int(ligne["t2_candidat_nfp"]),
            t2_meilleur_adverse=int(ligne["t2_meilleur_adverse"]),
            t2_elu_gauche=int(ligne["t2_elu_gauche"]),
            t2_elu_nfp=int(ligne["t2_elu_nfp"]),
            eu_exprimes=int(ligne["eu_exprimes"]),
            eu_partis={parti: int(ligne[f"eu_{parti.lower()}"]) for parti in PARTIS},
        )
        for ligne in lignes
    )

    return Donnees2024(
        circonscriptions=circonscriptions,
        transfert_net=float(diagnostic["transfert_net_votes"]),
        transfert_net_part=float(diagnostic["transfert_net_part_t2"]),
        transfert_net_ic95=(
            float(diagnostic["transfert_net_ic95"][0]),
            float(diagnostic["transfert_net_ic95"][1]),
        ),
        part_nfp_t1=float(diagnostic["part_nfp_t1"]),
        part_nfp_t2=float(diagnostic["part_nfp_t2"]),
        participation=float(diagnostic["participation_t2_sur_t1"]),
        bornes_goodman=(
            float(diagnostic["bornes_goodman_part_nfp_stable"][0]),
            float(diagnostic["bornes_goodman_part_nfp_stable"][1]),
        ),
        sawtooth=diagnostic.get("sawtooth_symetrique"),
        sawtooth_dans_intervalle=bool(diagnostic.get("sawtooth_dans_intervalle", False)),
        limites=tuple(diagnostic.get("limites", ())),
        transfert_net_hors_corse=_optionnel(
            diagnostic.get("transfert_hors_corse", {}).get("transfert_net_votes")
        ),
        transfert_net_part_hors_corse=_optionnel(
            diagnostic.get("transfert_hors_corse", {}).get("transfert_net_part_t2")
        ),
        transfert_net_ic95_hors_corse=(
            tuple(
                float(valeur)
                for valeur in diagnostic["transfert_hors_corse"]["transfert_net_ic95"]
            )
            if diagnostic.get("transfert_hors_corse", {}).get("transfert_net_ic95")
            else None
        ),
    )


def _optionnel(valeur: Optional[object]) -> Optional[float]:
    """Convertit une valeur JSON en flottant, ou ``None`` si elle manque."""
    if valeur is None:
        return None
    return float(valeur)


def _part_restante(
    circonscription: Circonscription,
    part_restee: Optional[object],
) -> float:
    """Part des votants du NFP restee au NFP, pour le scenario demande.

    ``None`` prend la borne **basse** de la circonscription (scenario le plus
    favorable aux coalitions etroites : le report de barrage leur revient) ;
    ``"haut"`` prend la borne **haute** (les votants du NFP restent au NFP) ;
    un flottant impose la meme valeur partout.
    """
    if part_restee is None:
        return circonscription.bornes_part_restee()[0]
    if part_restee == "bas":
        return circonscription.bornes_part_restee()[0]
    if part_restee == "haut":
        return circonscription.bornes_part_restee()[1]
    return float(part_restee)


def _siege_circonscription(
    circonscription: Circonscription,
    coalition: FrozenSet[str],
    part_restee: Optional[object],
) -> bool:
    """Le candidat de la coalition l'emporte-t-il dans cette circonscription ?

    Le modele compte une **liste unique** pour la coalition : elle gatherait
    les voix des partis membres, et sa part dans le bloc NFP au premier tour
    vaut la part de sa force T1 dans la force T1 du bloc NFP.

    Au second tour, les voix du NFP se decomposent en deux :

    - les voix des votants du NFP qui restent au NFP, au nombre de
      ``part_restee * rho * n1`` ; la coalition en capte sa part
      ``force_coalition / force_nfp`` ;
    - les votes gagnes a l'autre bloc entre les deux tours (« report de
      barrage ») : dans le contre-factual, le candidat de gauche est le seul
      candidat de gauche, donc ils iraient a la coalition. Un front etroit ne
      peut pas encaisser ce report-la.

    Le modele est donc **monotone** en ``part_restee`` : plus la part des
    votants du NFP restee au NFP est faible, plus la coalition etroite
    beneficie du report. C'est ce qui donne les deux bornes de la valeur.
    """
    if not coalition:
        return False
    force = circonscription.force_coalition(coalition)
    if force <= 0:
        return False

    if circonscription.t2_presents == 0:
        # Pas de second tour : le siege revient au premier de l'election.
        return force > circonscription.t1_meilleur_hors_nfp

    part = _part_restante(circonscription, part_restee)
    rho = circonscription.participation
    n1 = circonscription.t1_nfp
    n2 = circonscription.votes_nfp_t2
    if n1 <= 0:
        # Aucune base NFP identifiable au premier tour : la liste y est codee
        # ``REG`` (liste regionale). Concretement, en Polynesie francaise
        # (circonscription 98703, 3e circonscription du departement 987), le
        # candidat est porte par une liste regionale : ses voix de premier tour
        # ne sont pas identifiables comme NFP, donc le siege ne peut etre
        # attribue a la coalition par le modele. Ce siege est compte a part
        # dans le controle officiel.
        return False
    part_nfp = force / n1
    if part_nfp > 1.0:
        part_nfp = 1.0
    restants = part * rho * n1
    report_gagne = max(0.0, n2 - restants)
    votes_coalition = part_nfp * restants + report_gagne
    adversaire = circonscription.t2_meilleur_adverse
    return votes_coalition > adversaire


def valeur_sieges(
    donnees: Donnees2024,
    coalition: Iterable[str],
    part_restee: Optional[object] = None,
) -> int:
    """Nombre de sieges obtenus par une coalition, dans le modele fonde sur les donnees.

    Parameters
    ----------
    donnees:
        Agregats officiels charges par :func:`charger`.
    coalition:
        Partis du NFP reunis dans la coalition.
    part_restee:
        Part des votants du NFP restee au NFP au second tour. ``None`` prend
        la **borne basse** de chaque circonscription (scenario le plus
        favorable aux coalitions etroites).
    """
    membres = frozenset(coalition)
    return sum(
        1
        for circonscription in donnees.circonscriptions
        if _siege_circonscription(circonscription, membres, part_restee)
    )


def valeurs_coalition(
    donnees: Donnees2024,
    part_restee: Optional[object] = None,
) -> Dict[FrozenSet[str], int]:
    """Valeur (en sieges) de toutes les coalitions de parties du NFP."""
    return {
        frozenset(combinaison): valeur_sieges(donnees, combinaison, part_restee)
        for combinaison in _coalitions()
    }


def _coalitions() -> List[FrozenSet[str]]:
    """Toutes les coalitions de parties du NFP, de la vide a la totale."""
    coalitions: List[FrozenSet[str]] = []
    for taille in range(len(PARTIS) + 1):
        for combinaison in _combinaisons(PARTIS, taille):
            coalitions.append(frozenset(combinaison))
    return coalitions


def _combinaisons(elements: Sequence[str], taille: int) -> List[Tuple[str, ...]]:
    """Combinaisons de taille fixee (implementation locale, sans dependance)."""
    if taille == 0:
        return [()]
    resultat: List[Tuple[str, ...]] = []
    for index in range(len(elements) - taille + 1):
        for suite in _combinaisons(elements[index + 1:], taille - 1):
            resultat.append((elements[index],) + suite)
    return resultat


class JeuCoalitionDonnees(CoalitionGame):
    """Jeu de coalition en **sieges**, fonde sur les resultats officiels.

    Les joueurs sont les quatre partis du NFP (indices 0 a 3, dans l'ordre de
    :data:`PARTIS`). La fonction caracteristique est le nombre de sieges
    obtenue par la coalition : elle est lisible, non convexe en general, et
    c'est le point : la question instructive n'est pas « la fonction est-elle
    convexe ? » mais « quelle conclusion du modele estime survit a la
    confrontation aux donnees ? ».
    """

    def __init__(self, donnees: Donnees2024, part_restee: Optional[object] = None) -> None:
        self.donnees = donnees
        self.part_restee = part_restee

        def caracteristique(coalition: set) -> float:
            membres = frozenset(PARTIS[index] for index in coalition)
            return float(valeur_sieges(donnees, membres, part_restee))

        super().__init__(len(PARTIS), caracteristique, player_names=list(PARTIS))


def valeurs_shapley(
    donnees: Donnees2024,
    part_restee: Optional[object] = None,
) -> Dict[str, float]:
    """Valeurs de Shapley du modele fonde sur les donnees (en sieges).

    Le calcul est **exact** (organe ``shapley_value_exact`` de la serie) :
    quatre joueurs, dix-sept coalitions, aucune approximation.
    """
    jeu = JeuCoalitionDonnees(donnees, part_restee)
    valeurs = shapley_value_exact(jeu)
    return {PARTIS[index]: float(valeurs[index]) for index in range(len(PARTIS))}


def intervalle_shapley(donnees: Donnees2024) -> Dict[str, Tuple[float, float]]:
    """Intervalle des valeurs de Shapley, sur toute la fourchette du report.

    La valeur de Shapley est **lineaire** en la fonction caracteristique :
    l'intervalle s'obtient donc en evaluant l'organe sur les deux scenarios
    extremes du report :

    - ``"haut"`` : les votants du NFP restent au NFP, un front etroit ne
      capte pas le report de barrage ;
    - ``"bas"`` : le report revient a la coalition, qui peut etre etroite.

    Le couple returned est ``(borne_basse, borne_haute)``. **L'ordre n'est pas
    trivial** : le report de barrage accroit le pouvoir des fronts etroits et
    reduit celui des grands partis, si bien que la borne basse n'est pas
    toujours la meme pour tous les joueurs.

    Pour la coalition totale, les deux bornes coincident : ses voix au second
    tour sont **mesurees**, elle ne depend d'aucune hypothese de report.
    """
    sans_report = valeurs_shapley(donnees, "haut")
    avec_report = valeurs_shapley(donnees, "bas")
    return {
        parti: (min(sans_report[parti], avec_report[parti]), max(sans_report[parti], avec_report[parti]))
        for parti in PARTIS
    }
