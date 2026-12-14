"""Tests de la preuve PENDANTE : un marqueur de livraison qui DESIGNE une PR.

Un ``[DELIVERED] ... PR #N -- paths: ...`` n'est **pas** une preuve de
livraison : il **designe** la PR a verifier -- c'est la doctrine ecrite dans
le bandeau de ``coordination.tapis_diff`` (« un marqueur de fil n'est pas une
preuve de livraison : il designe la PR a verifier »).

La voie leger n'a pas le diff : elle ne peut donc pas dire « deja qualifie »
ni promettre « le claimer (paths:) puis le servir ». Elle **nome la preuve
qui manque**, pour que la lane verifie avant de servir -- sans quoi l'action
publique invitait a un claim que la porte de claim **refuse** (le claim livre
reste verrouille sur les chemins livres).

Temoin : le marqueur reel de #32029 (livraison partielle, PR fusionnee).
Aucun test ne touche le reseau.
"""
import sys
from datetime import UTC, datetime
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from coordination import tapis_marqueurs, tapis_rapide
from coordination import tapis_universel_rapport as tur

NOW = datetime(2026, 12, 14, 17, 0, tzinfo=UTC)
LANE = "myia-ai-01:CoursIA-2"

#: Le marqueur reel de #32029 (commentaire 7689176801, 14/12 05:57Z).
MARQUEUR = (
    "[DELIVERED] lane myia-po-2025:CoursIA -- PR #32042 -- paths: "
    "MyIA.AI.Notebooks/SymbolicAI/SymbolicLearning/SL-09-LLM-SymbolicLearning-Python.ipynb, "
    "scripts/notebook_tools/twin_pairs.d/sl-9-llm-symboliclearning/"
    "0008-2026-12-14-myia-po-2025-CoursIA.yaml "
    "-- correction Python partielle ; formulation C# reste signalee dans le fil.")

FIL = [{"created_at": "2026-12-14T05:57:13Z", "body": MARQUEUR,
         "user": {"login": "coursia-lane-po-2025"}}]


def _etat(numero: int = 32029):
    return tapis_rapide.Etat(numero=numero, titre="SL-09", labels=[],
                              cree_le="2026-12-14T03:28:42Z", parent=None,
                              famille=0, conteneur=False, consolidation=False)


def test_le_marqueur_qui_designe_une_pr_laisse_une_preuve_pendante():
    """Le marqueur designe une PR : la voie leger nomme la preuve qui manque."""
    e = _etat()
    evts = tapis_marqueurs.evenements(FIL)
    motif = tapis_rapide._livree({"comments": FIL}, e, evts, NOW)
    assert motif is None, "le marqueur ne designe aucune attestation : pas d'ecart LIVREE"
    assert any("livraison designee a la PR #32042" in n for n in e.notes), e.notes


def test_l_action_publiee_ne_promet_plus_un_claim_refuse():
    """L'action publique nomme la preuve a faire -- elle ne dit plus « claimer »."""
    e = _etat()
    evts = tapis_marqueurs.evenements(FIL)
    tapis_rapide._livree({"comments": FIL}, e, evts, NOW)
    action = tur.action_de(e, LANE, tur.QUALIFIE)
    assert "livraison designee a la PR #32042" in action, action
    assert "claimer" not in action, action
    assert "tapis_prise_en_charge.py" in action, action


def test_une_attestation_sans_pr_ne_laisse_pas_de_preuve_pendante():
    """Une attestation qui ne designe aucune PR : rien a verifier, rien a dire."""
    corps = ("[INFO] candidate-delivered : l'issue entiere est livree par la "
             "PR #32042, dossier complet.")
    fil = [{"created_at": "2026-12-14T05:57:13Z", "body": corps,
            "user": {"login": "coursia-lane-po-2028"}}]
    e = _etat(numero=29938)
    evts = tapis_marqueurs.evenements(fil)
    motif = tapis_rapide._livree({"comments": fil}, e, evts, NOW)
    assert motif is not None, "l'attestation ecarte l'issue (ecart LIVREE)"
    assert not any("livraison designee" in n for n in e.notes), e.notes
