"""Le perimetre DECLARE hors de la ligne du marqueur (#12072).

Ce que ces tests prouvent :

- une clause `paths:` ecrite **sur sa propre ligne** est lue par la preuve
  de la livraison -- le redacteur qui a scope voit sa scope lue ;
- la clause **du marqueur** prime (une seule lecture, pas deux) ;
- un commentaire **ambigu** (plusieurs marqueurs, ou plusieurs lignes
  `paths:`) ne donne **rien** : fail-CLOSED, l'issue reste dans la rotation ;
- l'**autorite** ne change pas : le verrou reste epic-wide (`paths: None`),
  seul le `scope_declared_off_marker` signale l'ecart ;
- la preuve certifie alors une livraison reellement faite : le marqueur
  reel de #34429 (PR #34648 fusionnee) sort de la rotation.

Aucun test ne touche le reseau : le marqueur utilise est celui de #34429,
recopie dans le depot.
"""
from __future__ import annotations

import sys
from datetime import UTC, datetime
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

import check_lane_claim  # noqa: E402
from coordination.tapis_cumul import COUVRE  # noqa: E402
from coordination.tapis_diff import decider, verdict  # noqa: E402
from coordination.tapis_hors_marqueur import (perimetre_hors_marqueur,  # noqa: E402
                                              suffixe_perimetre)
from coordination.tapis_lisibles import (ligne, perimetre,  # noqa: E402
                                         verifiables)
from coordination.tapis_marqueurs import _JAMAIS, evenements  # noqa: E402
from coordination.tapis_perimetre import attribution  # noqa: E402
from coordination.tapis_preuve import Preuve  # noqa: E402

#: Le marqueur `[DELIVERED]` reel de #34429 (25/12/2026, po-2024), recopie
#: verbatim : la clause `paths:` est sur sa PROPRE ligne (declaration hors
#: marqueur, #12072).
LIVRAISON = """[DELIVERED] lane myia-po-2024:CoursIA-2 — PR #34648 (head bcb26e5ca3c26) — PhysiqueML-15 (F5) : FEM P1 en témoin, propagation de messages from scratch.

paths: MyIA.AI.Notebooks/SciencesCalcul/Physique/PhysiqueML/PhysiqueML-15-Graphes-Maillage-Python.ipynb, MyIA.AI.Notebooks/SciencesCalcul/Physique/PhysiqueML/README.md"""

#: La `[CLAIMED]` reelle de #34429 : sa clause est SUR la ligne du marqueur.
CLAIM = """[CLAIMED] lane myia-po-2024:CoursIA-2 — créer PhysiqueML-15-Graphes-Maillage-Python.ipynb. -- paths: MyIA.AI.Notebooks/SciencesCalcul/Physique/PhysiqueML/PhysiqueML-15-Graphes-Maillage-Python.ipynb, MyIA.AI.Notebooks/SciencesCalcul/Physique/PhysiqueML/README.md"""

NOTEBOOK = "MyIA.AI.Notebooks/SciencesCalcul/Physique/PhysiqueML/PhysiqueML-15-Graphes-Maillage-Python.ipynb"
README = "MyIA.AI.Notebooks/SciencesCalcul/Physique/PhysiqueML/README.md"

QUAND = datetime(2026, 12, 25, 6, 27, 6, tzinfo=UTC)


def _comment(body: str) -> dict:
    return {"body": body, "created_at": QUAND.isoformat(),
            "author": {"login": "coursia-lane-po-2024"}}


def _evenement(body: str = LIVRAISON):
    return evenements([_comment(body)])[0]


def test_le_perimetre_hors_marqueur_est_lu():
    """La clause `paths:` de la ligne suivante est lue telle quelle."""
    assert perimetre_hors_marqueur(_evenement()) == [NOTEBOOK, README]


def test_la_clause_du_marqueur_prime():
    """Une clause sur la ligne du marqueur : la lecture hors-ligne ne dit rien."""
    corps = f"[DELIVERED] lane myia-po-2024:CoursIA-2 — PR #34648 -- paths: {NOTEBOOK}\n\npaths: {README}"
    assert perimetre_hors_marqueur(_evenement(corps)) == []


def test_deux_marqueurs_une_clause_ambigue_ne_donnent_rien():
    """Deux marqueurs : la clause n'appartient a aucun -- fail-CLOSED."""
    corps = f"[DELIVERED] lane myia-po-2024:CoursIA-2 — PR #34648\n\n[CLAIMED] lane myia-po-2024:CoursIA-2\n\npaths: {NOTEBOOK}"
    assert perimetre_hors_marqueur(_evenement(corps)) == []


def test_plusieurs_lignes_paths_ne_donnent_rien():
    """Deux lignes `paths:` : la clause est ambigue -- fail-CLOSED."""
    corps = f"[DELIVERED] lane myia-po-2024:CoursIA-2 — PR #34648\n\npaths: {NOTEBOOK}\n\npaths: {README}"
    assert perimetre_hors_marqueur(_evenement(corps)) == []


def test_le_verrou_autorite_reste_epic_wide():
    """#12072 : l'autorite n'est pas requalifiee -- le verrou reste global.

    La clause reste invisible de l'autorite (`paths` vide) et l'ecart reste
    signale (`scope_declared_off_marker`) : ce PR elargit la PREUVE, pas le
    verrou.
    """
    evenement = check_lane_claim._parse_claim_events({"body": LIVRAISON})[0]
    assert evenement.paths is None
    assert evenement.scope_declared_off_marker == [f"paths: {NOTEBOOK}, {README}"]


def test_la_livraison_hors_marqueur_devient_verifiable():
    """Le `[DELIVERED]` hors-ligne entre dans les livraisons lisibles."""
    assert verifiables(evenements([_comment(LIVRAISON)]), _JAMAIS)


def test_sans_le_perimetre_hors_marqueur_la_livraison_restait_invisible():
    """Le temoin negatif : sur la ligne seule, la preuve ne voyait rien."""
    marque = ligne(_evenement())
    assert perimetre(marque) == []
    assert perimetre(marque + suffixe_perimetre(_evenement())) == [NOTEBOOK, README]


def test_la_preuve_certifie_la_livraison_reelle():
    """Le verdict passe de `a_verifier` a `couvre` : l'issue sort de la rotation."""
    evenement = _evenement()
    marque = ligne(evenement) + suffixe_perimetre(evenement)
    preuve = Preuve((NOTEBOOK, README), "MERGED", True)
    attr = attribution(evenements([_comment(CLAIM), _comment(LIVRAISON)]))
    assert attr == [NOTEBOOK, README]
    etat, detail = verdict(marque, preuve, attr)
    assert etat == COUVRE, detail


def test_le_suffixe_ne_double_pas_la_clause_du_marqueur():
    """Une clause sur la ligne du marqueur : le suffixe est vide."""
    corps = f"[DELIVERED] lane myia-po-2024:CoursIA-2 — PR #34648 -- paths: {NOTEBOOK}"
    assert suffixe_perimetre(_evenement(corps)) == ""


class _Etat:
    """L'etat d'issue que `tapis_diff.decider` remplit."""

    def __init__(self):
        self.ecart = "LIVREE"
        self.motif = ""
        self.notes: list[str] = []


def test_le_decideur_certifie_la_livraison_reelle():
    """Le chemin de bout en bout : l'issue #34429 sort de la rotation.

    Temoin principal : sur le cablage d'avant, `decider` ne voyait aucune
    livraison verifiable et laissait l'issue dans la rotation.
    """
    etat = _Etat()
    code = decider(etat, [_comment(CLAIM), _comment(LIVRAISON)], "LIVREE",
                   lambda numero: Preuve((NOTEBOOK, README), "MERGED", True))
    assert code == "LIVREE", (code, etat.notes)
    assert not etat.notes, etat.notes
