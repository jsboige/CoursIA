#!/usr/bin/env python3
"""Tests du module pur de detection du marqueur de saut de CI (#32688).

Le marqueur agit sur le **message complet** du commit de tete : sujet comme
corps. Mesure du 2026-12-17 (PR #32498) -- **0** run `pull_request` cree sur la
tete dont le corps citait le marqueur en clair, **16** runs sur la tete
precedente de la meme branche (message sans marqueur), **16** runs de nouveau
apres un amend du message seul, a diff de code identique. Ces tests pinent la
detection ; le comportement de bout en bout est dans `test_pr_gate.py` (le
canary nomme la cause) et `test_pr_gate_missing.py` (le diagnostic des causes
reconnait le corps).

Run: python -m pytest scripts/tests/test_pr_gate_skip_token.py -q
"""

import os
import sys

sys.path.insert(0, os.path.join(
    os.path.dirname(os.path.dirname(os.path.abspath(__file__))), "ci"))

from pr_gate_skip_token import (  # noqa: E402
    BODY, SUBJECT, cause_detail, find_skip_token, locate_skip_token,
    split_message, verdict_note,
)


def test_le_marqueur_du_sujet_est_trouve():
    assert find_skip_token("chore(nb): [skip ci] re-attestation") == "[skip ci]"


def test_le_marqueur_du_corps_est_trouve():
    """Le cas mesure du 2026-12-17 : le marqueur cite dans la PROSE du corps."""
    message = (
        "fix(ci,#32498): le temoin de la promesse quotidienne\n\n"
        "la forme ` on main [skip ci]` est mesuree sur origin/main"
    )
    assert find_skip_token(message) == "[skip ci]"
    assert locate_skip_token(message) == ("[skip ci]", BODY)


def test_un_message_sans_marqueur_ne_rend_rien():
    assert find_skip_token("fix(ci): le temoin") is None
    assert locate_skip_token("fix(ci): le temoin") is None
    assert cause_detail("fix(ci): le temoin") is None
    assert verdict_note("fix(ci): le temoin") == ""


def test_la_detection_ne_depend_pas_de_la_casse():
    assert find_skip_token("chore: [SKIP CI] bump") == "[skip ci]"


def test_les_autres_marqueurs_de_gitHub_sont_reconnus():
    for token in ("[ci skip]", "[no ci]", "[skip actions]", "[actions skip]"):
        assert find_skip_token(f"chore: {token} bump") == token


def test_la_position_est_nommee():
    assert locate_skip_token("chore: [skip ci] bump")[1] == SUBJECT
    assert locate_skip_token("sujet\n\ncorps [no ci] ici")[1] == BODY


def test_un_message_vide_ne_presuppose_rien():
    assert split_message("") == ("", "")
    assert find_skip_token("") is None
    assert locate_skip_token("") is None
    assert verdict_note("") == ""


def test_le_complement_de_verdict_est_un_texte_qui_nomme_la_cause():
    """Le complement ne porte ni code de sortie ni decision : il nomme."""
    note = verdict_note("sujet\n\ncorps [skip ci] ici")
    assert "CAUSE ETABLIE" in note
    assert "corps" in note
    assert "[skip ci]" in note
