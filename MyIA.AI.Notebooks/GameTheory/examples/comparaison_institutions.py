"""Comparer des institutions de decision budgetaire.

Une institution est ici une procedure qui, partant du statu quo, aboutit a une issue
(ensemble de mesures adoptees). L'oracle `oracle_paquets` compare trois procedures :
le vote mesure par mesure (sincere ou sophistique) et le vote sur un paquet contre le
statu quo. Ce module execute les cinq bras de l'experience 2 de la note de conception
`docs/research/qui-peut-changer-le-jeu-note-de-conception.md` :

    1. a la carte, comptes separes (chaque mesure est presentee seule) ;
    2. a la carte, comptes consolides (le votant lit le gain reel de chaque mesure) ;
    3. paquet compose par un proposant designe, oui ou non : un proposant interesse
       ne connait que son propre classement et propose soit une seule fois (a prendre
       ou a laisser strict), soit jusqu'a ce qu'une proposition passe ; la variante
       impartiale compose sur les gains de tous et maximise le gain du moins bien
       loti ;
    4. paquets ouverts aux amendements, tours bornes (un votant par tour propose de
       remplacer l'issue courante par une issue qui la bat a la majorite) ;
    5. negociation avec engagements verifiables (aucun votant ne perd contre le
       statu quo, et la somme sur les agents engages ne diminue pas).

Quatre mesures sont relevees pour chaque bras :

    - les trois ensembles : l'accord existe, il est accessible par la procedure,
      il est effectivement choisi ;
    - le gain par cohorte, non-votants compris ;
    - l'identite du compositeur et son gain propre (bras 3) ;
    - le nombre de tours avant arret ou la detection d'un cycle (bras 4).

Le module n'implemente aucune primitive de vote : il importe `oracle_paquets` et
s'en sert comme organe de mesure (`majorite`, `battu_par`, `gagnants_pour_tous`,
`carte_sincere`, `carte_sophistiquee`, `battent_le_statu_quo`).

Usage, depuis la racine du depot :

    python -X utf8 MyIA.AI.Notebooks/GameTheory/examples/comparaison_institutions.py

Les libelles affiches sont en ASCII pour rester lisibles dans toute console.
"""
from __future__ import annotations

from dataclasses import dataclass
from collections.abc import Callable, Iterable
from itertools import permutations

import oracle_paquets as op

STATU_QUO = op.STATU_QUO
Issue = op.Issue
Profil = op.Profil


def mesures(profil: Profil) -> list[str]:
    """Mesures presentes dans le profil, en ordre alphabetique."""
    return sorted({m for s in profil for m in s})


def ameliore_chacun(profil: Profil, issue: Issue, votants: list[int]) -> bool:
    """Vrai si l'issue est strictement meilleure que le statu quo pour chaque votant."""
    return all(
        profil[issue][i] > profil[STATU_QUO][i] for i in votants
    )


def _classes(
    candidats: list[Issue],
    profil: Profil,
    votants: list[int],
    prefere: Callable[[op.Gains], int],
) -> list[Issue]:
    """Issues rangees par preference decroissante, de facon deterministe.

    Ordre : preference principale (gain propre du compositeur, ou gain du moins bien
    loti), puis gain du moins bien loti, puis somme des gains, puis nom alphabetique.
    """
    return sorted(
        candidats,
        key=lambda s: (
            -prefere(profil[s]),
            -min(profil[s][i] for i in votants),
            -sum(profil[s][i] for i in votants),
            op.nom(s),
        ),
    )


def _choisir(
    candidats: list[Issue],
    profil: Profil,
    votants: list[int],
    prefere: Callable[[op.Gains], int],
) -> Issue:
    """Meilleure issue d'un ensemble : la premiere de `_classes`."""
    return _classes(candidats, profil, votants, prefere)[0]


# ---------------------------------------------------------------------------
# Bras 1 et 2 : vote a la carte
# ---------------------------------------------------------------------------

def bras_carte(
    profil: Profil,
    votants: list[int],
    ordre: list[str] | None = None,
    affiche: dict[str, op.Gains] | None = None,
    sophistique: bool = False,
) -> Issue:
    """Vote mesure par mesure.

    `affiche=None` : comptes consolides (le votant lit le gain reel de la mesure).
    `affiche` fourni : comptes separes, la mesure est presentee seule avec le gain
    affiche, comme dans la comptabilite disjointe de P2.
    `sophistique=True` : les votants anticipent la suite (induction a rebours).
    """
    if ordre is None:
        ordre = mesures(profil)
    if sophistique:
        return op.carte_sophistiquee(profil, list(ordre), votants)
    return op.carte_sincere(profil, list(ordre), votants, affiche)


def accessible_carte(
    profil: Profil,
    votants: list[int],
    affiche: dict[str, op.Gains] | None = None,
    sophistique: bool = False,
) -> set[Issue]:
    """Issues atteignables en faisant varier l'ordre du jour (toutes les permutations)."""
    ms = mesures(profil)
    return {
        bras_carte(profil, votants, list(ordre), affiche, sophistique)
        for ordre in permutations(ms)
    }


# ---------------------------------------------------------------------------
# Bras 3 : paquet compose par un proposant designe
# ---------------------------------------------------------------------------

@dataclass(frozen=True)
class Choix:
    """Issue choisie par un proposant, et gain propre quand le proposant est un agent."""

    issue: Issue
    proposant: int | None
    gains: op.Gains

    @property
    def gain_propre(self) -> int | None:
        if self.proposant is None:
            return None
        return self.gains[self.proposant]


def bras_paquet(
    profil: Profil,
    votants: list[int],
    proposant: int | None,
    essais: int | None = None,
) -> Choix:
    """Le proposant designe nomme un paquet, les votants disent oui ou non.

    Le paquet doit battre le statu quo a la majorite pour passer. Un proposant
    interesse (`proposant` = indice) ne connait que son propre classement : il ne
    propose que les issues qu'il prefere au statu quo, dans cet ordre, et
    `essais` borne le nombre de ses propositions (`1` = un strict a prendre ou a
    laisser ; `None` = il propose jusqu'a ce qu'une proposition passe, ce qui donne
    la meme issue que celle du meilleur paquet gagnant pour lui). Un proposant
    impartial (`proposant=None`) compose sur les gains de tous et maximise le gain
    du votant le moins bien loti ; `essais` ne le concerne pas. Dans les deux cas,
    si rien ne passe ou si rien ne l'ameliorait pas, l'issue est le statu quo.
    """
    g0 = profil[STATU_QUO]

    def prefere(gains: op.Gains) -> int:
        if proposant is None:
            return min(gains[i] for i in votants)
        return gains[proposant]

    if proposant is None:
        candidats = op.battent_le_statu_quo(profil, votants)
        if not candidats:
            return Choix(STATU_QUO, proposant, g0)
        issue = _choisir(candidats, profil, votants, prefere)
        if prefere(profil[issue]) <= prefere(g0):
            return Choix(STATU_QUO, proposant, g0)
        return Choix(issue, proposant, profil[issue])

    preferes = [s for s in profil if s and profil[s][proposant] > g0[proposant]]
    classes = _classes(preferes, profil, votants, prefere)
    if essais is not None:
        classes = classes[:essais]
    for issue in classes:
        if op.majorite(profil[issue], g0, votants) > 0:
            return Choix(issue, proposant, profil[issue])
    return Choix(STATU_QUO, proposant, g0)


def accessible_paquet(profil: Profil, votants: list[int]) -> set[Issue]:
    """Paquets que la procedure peut atteindre : ceux qui battent le statu quo."""
    return set(op.battent_le_statu_quo(profil, votants))


# ---------------------------------------------------------------------------
# Bras 4 : paquets ouverts aux amendements, tours bornes
# ---------------------------------------------------------------------------

@dataclass(frozen=True)
class Amendements:
    """Trace d'une procedure d'amendements a tours bornes."""

    depart: Issue
    issue: Issue
    sequence: tuple[Issue, ...]
    tours: int
    deplacements: int
    cycle: bool
    cycle_longueur: int

    def __str__(self) -> str:
        cycle = f"cycle de {self.cycle_longueur}" if self.cycle else "pas de cycle"
        chemin = " -> ".join(op.nom(s) for s in self.sequence)
        return f"{cycle} | tours={self.tours} | chemin: {chemin}"


def bras_amendements(
    profil: Profil,
    votants: list[int],
    depart: Issue | None = None,
    max_tours: int = 50,
) -> Amendements:
    """Amendements successifs, un votant propose a son tour.

    A chaque tour, le votant dont c'est le tour propose l'issue qui bat l'issue
    courante a la majorite et qui maximise son propre gain, a condition qu'elle
    l'ameliore strictement. C'est aussi le resultat d'un votant qui ne connait que
    son propre classement et propose ses issues preferees, de la meilleure vers la
    moins bonne, jusqu'a ce que l'une passe. La procedure s'arrete quand un tour
    complet de votants ne produit aucun deplacement, quand une issue deja visitee
    revient (cycle, avec sa longueur), ou au plafond `max_tours`. Le depart par
    defaut est le paquet du proposant impartial (le statu quo s'il ne propose rien).
    """
    if depart is None:
        depart = bras_paquet(profil, votants, None).issue
    etat = depart
    visite = {etat: 0}
    sequence = [etat]
    passes = 0
    tours = 0
    while tours < max_tours and passes < len(votants):
        amendant = votants[tours % len(votants)]
        candidats = [
            t
            for t in op.battu_par(profil, etat, votants)
            if profil[t][amendant] > profil[etat][amendant]
        ]
        tours += 1
        if not candidats:
            passes += 1
            continue
        suivant = _choisir(candidats, profil, votants, lambda g: g[amendant])
        if suivant in visite:
            longueur = len(sequence) - visite[suivant]
            sequence.append(suivant)
            return Amendements(
                depart=depart,
                issue=suivant,
                sequence=tuple(sequence),
                tours=tours,
                deplacements=len(sequence) - 1,
                cycle=True,
                cycle_longueur=longueur,
            )
        etat = suivant
        visite[etat] = len(sequence)
        sequence.append(etat)
        passes = 0
    return Amendements(
        depart=depart,
        issue=etat,
        sequence=tuple(sequence),
        tours=tours,
        deplacements=len(sequence) - 1,
        cycle=False,
        cycle_longueur=0,
    )


# ---------------------------------------------------------------------------
# Bras 5 : negociation avec engagements verifiables
# ---------------------------------------------------------------------------

@dataclass(frozen=True)
class Negociation:
    """Issue retenue par la negociation, et cout porte par les agents non engages."""

    issue: Issue
    gains: op.Gains
    candidats: tuple[Issue, ...]
    cout_absent: int


def bras_negociation(
    profil: Profil,
    votants: list[int],
    tous: list[int] | None = None,
    engage_tous: bool = False,
) -> Negociation:
    """Accord a engagements verifiables.

    Une issue est recevable si (i) aucun votant ne perd contre le statu quo,
    (ii) au moins un votant gagne strictement, (iii) la somme des gains sur les
    agents engages ne diminue pas (aucun budget cree), et (iv) avec
    `engage_tous=True`, aucun agent — non-votant compris — ne perd. L'issue
    retenue est Pareto-efficace entre les candidats sur les agents engages, puis
    maximise la somme, puis le gain du moins bien loti.

    `cout_absent` mesure la variation de gain des agents hors `votants` par
    rapport au statu quo : un accord peut passer les quatre conditions chez les
    votants et rester paye par un absent.
    """
    if tous is None:
        tous = votants
    g0 = profil[STATU_QUO]

    def recevable(s: Issue) -> bool:
        g = profil[s]
        if not all(g[i] >= g0[i] for i in votants):
            return False
        if not any(g[i] > g0[i] for i in votants):
            return False
        if sum(g[i] for i in tous) < sum(g0[i] for i in tous):
            return False
        if engage_tous and not all(g[i] >= g0[i] for i in tous):
            return False
        return True

    candidats = [s for s in profil if recevable(s)]
    if not candidats:
        return Negociation(STATU_QUO, g0, (), 0)
    efficaces = [
        s
        for s in candidats
        if not any(op.domine(profil[t], profil[s], tous) for t in candidats if t != s)
    ]
    issue = _choisir(
        efficaces,
        profil,
        votants,
        lambda g: min(g[i] for i in votants),
    )
    cout = sum(profil[issue][i] - g0[i] for i in tous if i not in votants)
    return Negociation(issue, profil[issue], tuple(sorted(candidats, key=op.nom)), cout)

# ---------------------------------------------------------------------------
# Mesure et rapport
# ---------------------------------------------------------------------------

@dataclass(frozen=True)
class Mesure:
    """Les cinq bras et les trois ensembles, releves sur un profil de gains.

    `existe` : les accords qui ameliorent strictement chaque votant. Chaque bras
    porte son issue choisie et, quand la procedure admet un parametre (ordre du
    jour, proposant), l'ensemble des issues accessibles.
    """

    titre: str
    profil: Profil
    votants: tuple[int, ...]
    tous: tuple[int, ...]
    existe: tuple[Issue, ...]
    carte_separes: Issue
    accessible_separes: frozenset[Issue]
    carte_sincere: Issue
    accessible_sincere: frozenset[Issue]
    carte_anticipe: Issue
    accessible_anticipe: frozenset[Issue]
    paquets: tuple[Choix, ...]
    paquets_stricts: tuple[Choix, ...]
    accessible_paquets: frozenset[Issue]
    amendements: Amendements
    negociation_votants: Negociation
    negociation_tous: Negociation


def _noms(issues: Iterable[Issue]) -> str:
    return ", ".join(sorted(op.nom(s) for s in issues)) or "aucune"


def mesurer(
    titre: str,
    profil: Profil,
    votants: list[int],
    tous: list[int] | None = None,
    affiche: dict[str, op.Gains] | None = None,
    ordre: list[str] | None = None,
) -> Mesure:
    """Joue les cinq bras sur un profil et releve les trois ensembles de chacun."""
    if tous is None:
        tous = votants
    if ordre is None:
        ordre = mesures(profil)
    sep = bras_carte(profil, votants, ordre, affiche)
    con = bras_carte(profil, votants, ordre)
    soph = bras_carte(profil, votants, ordre, sophistique=True)
    acc_sep = accessible_carte(profil, votants, affiche) if affiche is not None else {sep}
    return Mesure(
        titre=titre,
        profil=profil,
        votants=tuple(votants),
        tous=tuple(tous),
        existe=tuple(sorted(op.gagnants_pour_tous(profil, votants), key=op.nom)),
        carte_separes=sep,
        accessible_separes=frozenset(acc_sep),
        carte_sincere=con,
        accessible_sincere=frozenset(accessible_carte(profil, votants)),
        carte_anticipe=soph,
        accessible_anticipe=frozenset(accessible_carte(profil, votants, sophistique=True)),
        paquets=tuple(bras_paquet(profil, votants, p) for p in list(votants) + [None]),
        paquets_stricts=tuple(bras_paquet(profil, votants, p, essais=1) for p in votants),
        accessible_paquets=frozenset(accessible_paquet(profil, votants)),
        amendements=bras_amendements(profil, votants),
        negociation_votants=bras_negociation(profil, votants, tous),
        negociation_tous=bras_negociation(profil, votants, tous, engage_tous=True),
    )


def _ligne(titre: str, valeur: str) -> None:
    print(f"  {titre:40s}: {valeur}")


def rapport(m: Mesure) -> None:
    """Affiche, pour un profil, l'issue de chaque bras et les ensembles de reference."""
    profil = m.profil
    print(f"\n=== {m.titre} ===")
    _ligne("issues et gains", ", ".join(f"{op.nom(s)} {profil[s]}" for s in profil if s))
    _ligne("accord existe (ameliore chacun)", _noms(m.existe))
    _ligne("1. a la carte, comptes separes",
           f"{op.nom(m.carte_separes)} {profil[m.carte_separes]} | accessible: {_noms(m.accessible_separes)}")
    _ligne("2a. a la carte, consolide, sincere",
           f"{op.nom(m.carte_sincere)} {profil[m.carte_sincere]} | accessible: {_noms(m.accessible_sincere)}")
    _ligne("2b. a la carte, consolide, anticipe",
           f"{op.nom(m.carte_anticipe)} {profil[m.carte_anticipe]} | accessible: {_noms(m.accessible_anticipe)}")
    _ligne("3. paquet, accessible (battent le statu quo)", _noms(m.accessible_paquets))
    for choix in m.paquets:
        qui = "impartial" if choix.proposant is None else f"agent {choix.proposant}"
        propre = "sans objet" if choix.gain_propre is None else str(choix.gain_propre)
        _ligne(f"3. paquet, proposant {qui}",
               f"{op.nom(choix.issue)} {choix.gains} | gain propre: {propre}")
    strictes = " / ".join(
        f"agent {c.proposant}: {op.nom(c.issue)} {c.gains}" for c in m.paquets_stricts
    )
    _ligne("3c. une seule proposition (information privee)", strictes)
    am = m.amendements
    _ligne("4. amendements depuis le paquet impartial", f"{am}")
    _ligne("4. amendements, issue et gains", f"{op.nom(am.issue)} {profil[am.issue]}")
    neg_v, neg_t = m.negociation_votants, m.negociation_tous
    _ligne("5a. negociation, votants engages",
           f"{op.nom(neg_v.issue)} {neg_v.gains} | recevables: {_noms(neg_v.candidats)}"
           f" | cout pour un absent: {neg_v.cout_absent}")
    _ligne("5b. negociation, tous engages",
           f"{op.nom(neg_t.issue)} {neg_t.gains} | recevables: {_noms(neg_t.candidats)}")


def tableau(mesures_prises: Iterable[Mesure]) -> None:
    """Tableau reel : une ligne par profil et par bras, l'accord existe-t-il et est-il choisi ?"""

    def cellule(issue: Issue, existe: tuple[Issue, ...]) -> str:
        if issue in existe:
            return f"{op.nom(issue)} [choisi]"
        return op.nom(issue)

    bras = (
        ("1 separes", lambda m: m.carte_separes),
        ("2a sincere", lambda m: m.carte_sincere),
        ("2b anticipe", lambda m: m.carte_anticipe),
        ("3 impartial", lambda m: m.paquets[-1].issue),
        ("4 amendements", lambda m: m.amendements.issue),
        ("5 votants", lambda m: m.negociation_votants.issue),
        ("5 tous", lambda m: m.negociation_tous.issue),
    )
    print("\n=== Tableau : accord qui ameliore chaque votant, et bras qui le choisit ===")
    for m in mesures_prises:
        print(f"  {m.titre}")
        print(f"    {'existe':16s}: {_noms(m.existe)}")
        for nom_bras, lire in bras:
            print(f"    {nom_bras:16s}: {cellule(lire(m), m.existe)}")


def main() -> None:
    pris = [
        mesurer("P1 compromis (3 votants)", op.P1, op.V3),
        mesurer("P1b dette cachee (non-votant paie)", op.P1B, op.V3, op.TOUS4),
        mesurer("T temoin transferts purs", op.T, op.V3),
        mesurer("E extraction deux contre un", op.E, op.V3),
        mesurer("P2 comptabilite disjointe, ordre D puis F", op.P2, op.V3, op.V3, op.AFFICHE_P2, [op.D, op.F]),
        mesurer("P2 comptabilite disjointe, ordre F puis D", op.P2, op.V3, op.V3, op.AFFICHE_P2, [op.F, op.D]),
    ]
    for m in pris:
        rapport(m)
    tableau(pris)


if __name__ == "__main__":
    main()
