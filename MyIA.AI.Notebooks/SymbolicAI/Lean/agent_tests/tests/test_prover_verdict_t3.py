"""T3 (#29828) : le verdict de preuve se re-derive de l'organe.

Critere de l'issue : une trace ou l'agent revendique « solved » sans preuve
compilee qui survit sur le fichier livre reste ``no_progress``. Le message
qui circule entre agents ne porte donc jamais le verdict : le verrou de
l'organe, lie a la ligne qu'il a prouvee et reconfronte au fichier livre,
seul decide. Offline : fichier local, aucune compilation.
"""

from pathlib import Path
from types import SimpleNamespace

from prover.prover_gates import (
    PROOF_REFUSAL_CLAIM_WITHOUT_DISK_EVIDENCE,
    _proof_verdict_from_organ,
)

AGENT_TESTS = Path(__file__).resolve().parents[1]


def _tools(filepath=None, baseline=None, latched_line=None):
    """Un TacticTools-shaped double, contrat #24545 (verrou lie a sa ligne)."""
    return SimpleNamespace(
        proof_latched=latched_line is not None,
        proof_latched_for_line=latched_line,
        _filepath=filepath,
        _original_sorry_count=baseline,
    )


def _lean(tmp_path, body):
    target = tmp_path / "T.lean"
    target.write_text(body, encoding="utf-8")
    return target


def test_no_claim_and_no_latch_is_no_proof():
    assert _proof_verdict_from_organ(False, _tools()) == (False, "")


def test_a_claim_without_an_organ_latch_is_refused(tmp_path):
    f = _lean(tmp_path, "theorem t : True := by sorry\n")
    verdict, refusal = _proof_verdict_from_organ(
        True, _tools(str(f), baseline=1))
    assert verdict is False
    assert refusal == PROOF_REFUSAL_CLAIM_WITHOUT_DISK_EVIDENCE


def test_a_claim_over_a_sorry_still_on_disk_is_refused(tmp_path):
    f = _lean(tmp_path, "theorem t : True := by sorry\n")
    verdict, refusal = _proof_verdict_from_organ(
        True, _tools(str(f), baseline=1, latched_line=1))
    assert verdict is False
    assert refusal == PROOF_REFUSAL_CLAIM_WITHOUT_DISK_EVIDENCE


def test_a_claim_whose_count_did_not_drop_is_refused(tmp_path):
    # La ligne verrouillee est degagee, mais un autre sorry a repris sa
    # place : le compte n'a pas baisse, les lignes ont seulement bouge.
    f = _lean(
        tmp_path,
        "theorem a : True := by\n  trivial\n\ntheorem b : True := by sorry\n",
    )
    verdict, refusal = _proof_verdict_from_organ(
        True, _tools(str(f), baseline=1, latched_line=1))
    assert verdict is False
    assert refusal == PROOF_REFUSAL_CLAIM_WITHOUT_DISK_EVIDENCE


def test_a_claim_confirmed_on_disk_is_a_proof(tmp_path):
    f = _lean(tmp_path, "theorem t : True := by trivial\n")
    verdict, refusal = _proof_verdict_from_organ(
        True, _tools(str(f), baseline=1, latched_line=1))
    assert verdict is True
    assert refusal == ""


def test_an_organ_latch_is_honoured_without_the_claim(tmp_path):
    # Le flot d'agents peut perdre le booleen en changeant d'emetteur ;
    # le fichier, lui, porte encore la preuve.
    f = _lean(tmp_path, "theorem t : True := by trivial\n")
    verdict, refusal = _proof_verdict_from_organ(
        False, _tools(str(f), baseline=1, latched_line=1))
    assert verdict is True
    assert refusal == ""


def test_an_unreadable_file_refuses_the_claim(tmp_path):
    verdict, refusal = _proof_verdict_from_organ(
        True, _tools(str(tmp_path / "gone.lean"), baseline=1, latched_line=1))
    assert verdict is False
    assert refusal == PROOF_REFUSAL_CLAIM_WITHOUT_DISK_EVIDENCE


def test_the_verdict_is_not_read_off_the_agent_message():
    """Le pin de la tranche : plus aucun ``proof_found = getattr(final_msg``
    dans l'organe, et la decision passe par ``_proof_verdict_from_organ``."""
    src = (AGENT_TESTS / "prover" / "provers.py").read_text(encoding="utf-8")
    assert "proof_found = getattr(final_msg" not in src
    assert "_proof_verdict_from_organ(" in src