"""Garde : ``clean_response`` retire le balisage d'appel d'outil d'une reponse.

Bug-class : un modele peut serialiser son appel d'outil dans le CONTENU du
message, en plus de l'appel structure. Observe sur la re-execution du carnet
Lean-09 avec GLM derriere la facade Claudish : sept blocs
``<|DSML| calls> ...`` affiches dans les transcripts des demonstrations,
alors que la delegation avait deja ete executee par le canal structure.

Deux proprietes du balisage reel sont mesurees, pas supposees :
  - la barre est PLEINE-LARGEUR (U+FF5C, celle qu'emet le modele) et doit
    etre reconnue comme la barre ASCII, sinon la garde passe en local et
    echoue en re-execution reelle ;
  - le bloc n'est pas referme par le modele : son dernier ``parameter``
    (``context``) s'etalait sur plusieurs lignes, lignes vides et lignes
    d'apparence redactionnelle comprises. Un traitement qui reprendrait a la
    premiere ligne vide laisserait donc fuiter du contenu de parametre.
"""

import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))

from lean09_sk.orchestration import _TOOL_CALL_ONLY, clean_response  # noqa: E402

BAR = "｜｜"

# Bloc reel, barres pleines-largeurs (U+FF5C), tel qu'emis par le modele :
# jamais referme, et son parametre `context` court sur plusieurs lignes.
DSML_UNCLOSED = (
    f"<{BAR}DSML{BAR} calls>\n"
    f"<{BAR}DSML{BAR} invoke name=\"state-delegate_to_agent\">\n"
    f"<{BAR}DSML{BAR} parameter name=\"agent\" string=\"true\">"
    f"TacticAgent</{BAR}DSML{BAR} parameter>\n"
    f"<{BAR}DSML{BAR} parameter name=\"context\" string=\"true\">"
    "BUT: theorem pow_add_manual (a m n : Nat) : a ^ (m + n) = a ^ m * a ^ n\n"
    "LEMME CLE (correspondance EXACTE au but):\n"
    "  Nat.pow_add (a m n : Nat) : a ^ (m + n) = a ^ m * a ^ n\n"
    "\n"
    "STRATEGIE RECOMMANDEE (une seule ligne):\n"
    "  exact Nat.pow_add a m n"
)

# Bloc ferme, imbrique (invoke contient deux parameter).
DSML_CLOSED = (
    f"<{BAR}DSML{BAR} calls>\n"
    f"<{BAR}DSML{BAR} invoke name=\"state-record_lemmas\">\n"
    f"<{BAR}DSML{BAR} parameter name=\"lemmas\">Nat.mul_comm</{BAR}DSML{BAR} parameter>\n"
    f"<{BAR}DSML{BAR} parameter name=\"note\">exact</{BAR}DSML{BAR} parameter>\n"
    f"</{BAR}DSML{BAR} invoke>\n"
    f"</{BAR}DSML{BAR} calls>"
)


def test_plain_text_is_kept():
    text = "Preuve trouvee.\n\n\n```lean\ntheorem t : n = n := by rfl\n```"
    assert clean_response(text) == (
        "Preuve trouvee.\n\n```lean\ntheorem t : n = n := by rfl\n```"
    )


def test_prose_before_an_unclosed_block_survives():
    """Cas mesure : prose, puis bloc jamais referme ; rien du parametre ne fuit."""
    reply = (
        "J'ai trouve un lemme decisif : `Nat.pow_add` correspond au but.\n"
        "    " + DSML_UNCLOSED
    )
    cleaned = clean_response(reply)
    assert cleaned == "J'ai trouve un lemme decisif : `Nat.pow_add` correspond au but."
    for leaked in ("DSML", "LEMME CLE", "STRATEGIE", "exact Nat.pow_add"):
        assert leaked not in cleaned


def test_unclosed_block_swallows_what_follows():
    """Un bloc laisse ouvert emporte la suite : c'est encore du parametre."""
    reply = "Analyse faite.\n" + DSML_UNCLOSED + "\n\nConclusion : preuve complete."
    assert clean_response(reply) == "Analyse faite."


def test_ascii_variant_is_removed_too():
    assert clean_response("<||DSML|| calls>") == _TOOL_CALL_ONLY


def test_block_only_reply_yields_marker():
    assert clean_response(DSML_UNCLOSED) == _TOOL_CALL_ONLY
    assert clean_response(DSML_CLOSED) == _TOOL_CALL_ONLY
    assert clean_response("   ") == ""


def test_closed_block_resumes_after_its_closing_tag():
    """Bloc ferme : on reprend apres la balise de fermeture, texte de la ligne compris."""
    reply = (
        "Analyse faite.\n"
        f"<{BAR}DSML{BAR} invoke name=\"state-record_lemmas\">\n"
        f"<{BAR}DSML{BAR} parameter name=\"lemmas\">Nat.add_zero</{BAR}DSML{BAR} parameter>\n"
        f"</{BAR}DSML{BAR} invoke> Conclusion : `exact Nat.add_zero` suffit.\n"
        "Suite de la prose."
    )
    cleaned = clean_response(reply)
    assert "DSML" not in cleaned
    assert cleaned == "Analyse faite.\nConclusion : `exact Nat.add_zero` suffit.\nSuite de la prose."


def test_two_closed_blocks_keep_the_prose_between_them():
    """Deux blocs dans une meme reponse ne doivent pas emporter la prose mediane."""
    reply = "Premier point.\n" + DSML_CLOSED + "\nDeuxieme point.\n" + DSML_CLOSED + "\nTroisieme point."
    cleaned = clean_response(reply)
    assert "DSML" not in cleaned
    assert cleaned == "Premier point.\nDeuxieme point.\nTroisieme point."


def test_proof_outside_the_block_still_extractable():
    """Le texte nettoye doit rester exploitable par l'extraction de preuve."""
    from lean09_sk.orchestration import ProofAgentGroupChat
    from lean09_sk.state import ProofState

    state = ProofState()
    chat = ProofAgentGroupChat(agents={}, state=state, use_sk=False)
    reply = (
        "Lemmes enregistres.\n" + DSML_CLOSED
        + "\n\nVoici la preuve :\n```lean\ntheorem t : n = n := by rfl\n```"
    )
    chat._update_state_from_response("TacticAgent", clean_response(reply))
    assert state.final_proof == "theorem t : n = n := by rfl"


def test_orphan_closing_tag_does_not_open_a_block():
    """Une fermeture isolee est retiree sans faire fuiter la suite."""
    reply = (
        f"Lemmes enregistres.</{BAR}DSML{BAR} parameter>\n"
        f"<{BAR}DSML{BAR} invoke name=\"state-record_lemmas\">Nat.add_zero</{BAR}DSML{BAR} invoke>\n"
        "Puis la preuve."
    )
    cleaned = clean_response(reply)
    assert "DSML" not in cleaned
    assert cleaned == "Lemmes enregistres.\nPuis la preuve."
