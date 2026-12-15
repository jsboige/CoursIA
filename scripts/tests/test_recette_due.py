#!/usr/bin/env python3
"""Tests for ``scripts/coordination/recette_due.py`` -- the weekly recette turn.

The organ answers one question per lane: has it served a ``recette`` issue in the
last ``--window-days``? If not, which recette issue goes first? The tests pin:

  * the validator declaration (body line) and the fleet/non-fleet fallback;
  * "ball in the fleet's court" = the validator spoke after the last fleet comment;
  * a claim-only fleet comment is NOT a communication to the validator (#21988,
    voie b): [CLAIMED]/[CLAIMED-AMEND] alone never hands the ball back, a
    delivery or plain-prose answer does;
  * the weekly window (a visit on ANY recette issue counts as the turn);
  * the service order (held by another lane last, ball first, never served next,
    then oldest fleet communication);
  * the ball with the validator (#21279): when the fleet spoke last on EVERY
    recette issue, the organ does not name an issue to serve -- it reports the
    wait (rc 0, ``WAITING-VALIDATOR #N``) instead of pushing silent validators;
  * the rc contract (0 OK/NONE/WAITING-VALIDATOR, 1 DUE, 2 organ unreachable ->
    fail-open).

The live ``gh`` path is replayed in the PR body; these tests never call ``gh``.
Run: python -m pytest scripts/tests/test_recette_due.py
"""
from __future__ import annotations

import subprocess
import sys
from datetime import datetime, timezone
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "coordination"))

import recette_due as rd  # noqa: E402

NOW = datetime(2026, 10, 6, 12, 0, tzinfo=timezone.utc)
LANE = "myia-po-2023:CoursIA"
OTHER = "myia-po-2027:CoursIA-2"


def _c(login, created_at, body="note"):
    return {"author": {"login": login}, "createdAt": created_at, "body": body,
            "url": f"https://example.invalid/{login}/{created_at}"}


def _issue(number, comments, body="Recette.\n\nValidateur : @fmomo-ai\n"):
    return {"number": number, "title": f"recette {number}", "body": body, "comments": comments}


def _claim(lane, created_at, marker="CLAIMED"):
    return _c("jsboige", created_at, f"[{marker}] lane {lane} -- tour de recette")


# --- validator declaration and fleet membership ---------------------------------

def test_declared_validator_plain_and_bold():
    assert rd.declared_validator("x\nValidateur : @fmomo-ai\n") == "fmomo-ai"
    assert rd.declared_validator("**Validateur** : @Some-One") == "Some-One"
    assert rd.declared_validator("pas de ligne") is None


def test_fleet_membership():
    assert rd.is_fleet("jsboige") and rd.is_fleet("myia-ai-01")
    assert rd.is_fleet("github-actions[bot]")
    assert rd.is_fleet(None)
    assert not rd.is_fleet("fmomo-ai")


def test_fleet_membership_covers_every_lane_login():
    # Toutes les lanes ne signent pas `jsboige` : une lane peut poster sous
    # son propre login de siege. Ce login reste un login de la flotte.
    assert rd.is_fleet("myia-po-2023")
    assert rd.is_fleet("myia-po-2027")
    assert rd.is_fleet("myia-ai-01:CoursIA-2")
    assert not rd.is_fleet("fmomo-ai")
    assert not rd.is_fleet("association-bibliotheques-sonores")


def test_lane_app_identity_is_a_fleet_login():
    # Les identites d'App de lane postent POUR la flotte. L'organe lit les
    # commentaires par GraphQL, ou l'identite d'App est rendue SANS le suffixe
    # `[bot]` (la forme REST le porte) : le suffixe seul ne couvrait rien.
    # Mesure du 2026-12-14 : `coursia-lane-po-2027` et `coursia-lane-po-2028`.
    assert rd.is_fleet("coursia-lane-po-2027")
    assert rd.is_fleet("coursia-lane-po-2028")
    assert rd.is_fleet("coursia-lane-po-2028[bot]")
    assert not rd.is_fleet("coursia-laneur-du-destinataire")


def test_lane_app_message_is_not_a_validator_message():
    # #26242 et #26967 (2026-12-14) : le dernier « message destinataire » etait
    # en realite un message signe d'une identite d'App de lane. Lu comme une
    # reponse du validateur, il faisait annoncer « REPONSE DUE PAR LA FLOTTE »
    # alors que c'etait la flotte qui venait de parler.
    st = rd.assess_issue(
        _issue(26242, [_c("jsboige", "2026-09-09T09:52:55Z"),
                       _c("coursia-lane-po-2028", "2026-09-14T13:08:49Z",
                          "[RELEASED] lane myia-po-2028:CoursIA -- PR #30482 MERGED")],
               body="Recette.\n\nDestinataires : recetteur Sudoku (MOA externe)\n"
                    "Transmission : 2026-09-02\n"),
        LANE, NOW)
    assert st["validator"] is None
    assert st["last_validator_comment"] is None
    assert st["last_fleet_comment"] == "2026-09-14T13:08:49Z"
    assert st["ball_in_fleet_court"] is False
    assert st["ball_with_validator"] is True
    alerts = rd.board_alerts(st, NOW)
    assert not any(a.startswith("REPONSE DUE PAR LA FLOTTE") for a in alerts)


def test_lane_app_claim_only_comment_is_not_a_communication():
    # Un claim seul ne rend pas la balle au validateur (#21988, voie b) :
    # l'identite d'App change le statut de l'auteur, pas la grammaire.
    st = rd.assess_issue(
        _issue(26967, [_c("jsboige", "2026-09-06T02:11:57Z"),
                       _c("coursia-lane-po-2028", "2026-09-14T13:47:47Z",
                          "[CLAIMED] lane myia-po-2028:CoursIA-2 -- tour de recette")],
               body="Recette.\n\nDestinataires : Frederic (MOA externe)\n"
                    "Transmission : 2026-09-16\n"),
        LANE, NOW)
    assert st["last_validator_comment"] is None
    assert st["last_fleet_comment"] == "2026-09-06T02:11:57Z"
    assert st["ball_in_fleet_court"] is False


def test_lane_login_message_is_not_a_validator_message():
    # Cas #17586 (02/12) : l'issue ne declare PAS de validateur, donc tout
    # commentaire hors flotte passe pour le validateur. Le message de la lane
    # po-2023 (13:07Z) etait donc lu comme un message du validateur, et
    # l'organe annoncait « REPONSE DUE PAR LA FLOTTE » alors que c'etait la
    # flotte qui venait de parler.
    st = rd.assess_issue(
        _issue(1, [_c("jsboige", "2026-12-02T12:00:00Z"),
                   _c("myia-po-2023", "2026-12-02T13:07:00Z", "[ACTION] etat machine")],
               body="Recette.\n\nDestinataires : Association (MOA externe)\n"
                    "Transmission : 2026-09-24\n"),
        LANE, NOW)
    assert st["validator"] is None
    assert st["last_validator_comment"] is None
    assert st["last_fleet_comment"] == "2026-12-02T13:07:00Z"
    assert st["ball_in_fleet_court"] is False
    assert st["ball_with_validator"] is True


# --- per-issue assessment --------------------------------------------------------

def test_ball_in_fleet_court_when_validator_spoke_last():
    st = rd.assess_issue(_issue(1, [_c("jsboige", "2026-10-01T10:00:00Z"),
                                    _c("fmomo-ai", "2026-10-02T10:00:00Z")]), LANE, NOW)
    assert st["ball_in_fleet_court"] is True
    assert st["validator"] == "fmomo-ai"


def test_ball_with_validator_after_fleet_answer():
    st = rd.assess_issue(_issue(1, [_c("fmomo-ai", "2026-10-01T10:00:00Z"),
                                    _c("jsboige", "2026-10-02T10:00:00Z")]), LANE, NOW)
    assert st["ball_in_fleet_court"] is False


def test_undeclared_validator_falls_back_to_non_fleet_author():
    st = rd.assess_issue(_issue(1, [_c("jsboige", "2026-10-01T10:00:00Z"),
                                    _c("someone", "2026-10-03T10:00:00Z")], body="sans ligne"), LANE, NOW)
    assert st["validator"] is None
    assert st["ball_in_fleet_court"] is True


def test_declared_validator_ignores_other_outsiders():
    st = rd.assess_issue(_issue(1, [_c("jsboige", "2026-10-01T10:00:00Z"),
                                    _c("drive-by", "2026-10-03T10:00:00Z")]), LANE, NOW)
    assert st["ball_in_fleet_court"] is False


def test_lane_visit_read_from_claim_markers():
    st = rd.assess_issue(_issue(1, [_claim(LANE, "2026-10-03T12:00:00Z"),
                                    _claim(LANE, "2026-10-04T12:00:00Z", "DELIVERED")]), LANE, NOW)
    assert st["last_lane_visit"] == "2026-10-04T12:00:00Z"
    assert abs(st["lane_visit_age_days"] - 2.0) < 1e-9


# --- a claim is not a communication to the validator (#21988, voie b) -------------

def test_fleet_claim_without_followup_keeps_ball_in_fleet_court():
    st = rd.assess_issue(_issue(1, [_c("fmomo-ai", "2026-10-01T10:00:00Z"),
                                    _claim(LANE, "2026-10-02T10:00:00Z")]), LANE, NOW)
    assert st["ball_in_fleet_court"] is True
    assert st["last_fleet_comment"] is None


def test_claimed_amend_alone_is_not_a_communication():
    st = rd.assess_issue(_issue(1, [_c("fmomo-ai", "2026-10-01T10:00:00Z"),
                                    _claim(LANE, "2026-09-25T10:00:00Z"),
                                    _claim(LANE, "2026-10-02T10:00:00Z", "CLAIMED-AMEND")]), LANE, NOW)
    assert st["ball_in_fleet_court"] is True
    assert st["last_fleet_comment"] is None


def test_fleet_delivery_returns_the_ball_to_validator():
    st = rd.assess_issue(_issue(1, [_c("fmomo-ai", "2026-10-01T10:00:00Z"),
                                    _claim(LANE, "2026-10-02T10:00:00Z"),
                                    _claim(LANE, "2026-10-03T10:00:00Z", "DELIVERED")]), LANE, NOW)
    assert st["ball_in_fleet_court"] is False
    assert st["last_fleet_comment"] == "2026-10-03T10:00:00Z"


def test_dispatch_comment_claim_plus_delivered_counts_as_communication():
    body = f"[CLAIMED] lane {LANE} -- tour de recette\n[DELIVERED] lane {LANE} -- PR #21279"
    st = rd.assess_issue(_issue(1, [_c("fmomo-ai", "2026-10-01T10:00:00Z"),
                                    _c("jsboige", "2026-10-02T10:00:00Z", body)]), LANE, NOW)
    assert st["ball_in_fleet_court"] is False


def test_cited_claim_marker_in_fence_is_not_an_event():
    # Un claim cite verbatim dans un bloc de code n'enacte rien (clc #12072) :
    # le commentaire reste une communication de flotte ordinaire.
    body = "```text\n[CLAIMED] lane myia-po-2023:CoursIA -- citation\n```\nReponse au validateur."
    st = rd.assess_issue(_issue(1, [_c("fmomo-ai", "2026-10-01T10:00:00Z"),
                                    _c("jsboige", "2026-10-02T10:00:00Z", body)]), LANE, NOW)
    assert st["ball_in_fleet_court"] is False


def test_live_claim_of_other_lane_holds_the_issue():
    st = rd.assess_issue(_issue(1, [_claim(OTHER, "2026-10-06T08:00:00Z")]), LANE, NOW)
    assert st["held_by"] == [OTHER]


def test_stale_claim_of_other_lane_does_not_hold():
    st = rd.assess_issue(_issue(1, [_claim(OTHER, "2026-10-01T08:00:00Z")]), LANE, NOW)
    assert st["held_by"] == []


def test_released_claim_does_not_hold():
    st = rd.assess_issue(_issue(1, [_claim(OTHER, "2026-10-06T08:00:00Z"),
                                    _claim(OTHER, "2026-10-06T09:00:00Z", "RELEASED")]), LANE, NOW)
    assert st["held_by"] == []


# --- decision ----------------------------------------------------------------------

def _states(*issues):
    return [rd.assess_issue(i, LANE, NOW) for i in issues]


def test_none_without_recette_issue():
    assert rd.decide([], 7)["verdict"] == "NONE"


def test_ok_when_any_recette_issue_visited_this_week():
    res = rd.decide(_states(_issue(1, [_claim(LANE, "2026-10-03T12:00:00Z")]),
                            _issue(2, [])), 7)
    assert res["verdict"] == "OK" and res["issue"] == 1


def test_due_when_last_visit_older_than_window():
    # la balle est chez la flotte (le validateur a repondu en dernier) -> le tour est du
    res = rd.decide(_states(_issue(1, [_claim(LANE, "2026-09-25T12:00:00Z"),
                                       _c("fmomo-ai", "2026-09-26T12:00:00Z")])), 7)
    assert res["verdict"] == "DUE" and res["issue"] == 1


def test_due_order_ball_first_then_never_served():
    old_visit = _issue(1, [_claim(LANE, "2026-09-20T12:00:00Z")])
    never = _issue(2, [_c("jsboige", "2026-09-01T00:00:00Z")])
    ball = _issue(3, [_claim(LANE, "2026-09-21T12:00:00Z"), _c("fmomo-ai", "2026-09-22T12:00:00Z")])
    assert rd.decide(_states(old_visit, never, ball), 7)["issue"] == 3
    assert rd.decide(_states(old_visit, never), 7)["issue"] == 2


def test_due_order_oldest_fleet_communication_last_criterion():
    # #21988 : un claim n'est pas une communication -- le critere de recence ne
    # lit que les communications (prose, livraisons). Les deux issues portent un
    # claim de la lane (visite recentes identiques), la prose de flotte tranche.
    a = _issue(1, [_claim(LANE, "2026-09-05T12:00:00Z"), _c("jsboige", "2026-09-20T12:00:00Z")])
    b = _issue(2, [_claim(LANE, "2026-09-05T12:00:00Z"), _c("jsboige", "2026-09-10T12:00:00Z")])
    assert rd.decide(_states(a, b), 7)["issue"] == 2


def test_abandoned_claim_issue_comes_back_into_service():
    # Pathologie #21988 mesuree : un claim pose puis abandonne laissait l'issue
    # en WAITING-VALIDATOR alors que personne n'attend de reponse. Voie b : la
    # balle reste chez la flotte, l'issue redevient servable et passe en tete.
    starved = _issue(2, [_claim(LANE, "2026-09-20T10:00:00Z")])
    pathology = _issue(1, [_c("fmomo-ai", "2026-10-01T10:00:00Z"),
                           _claim(OTHER, "2026-10-02T10:00:00Z")])
    res = rd.decide(_states(starved, pathology), 7)
    assert res["verdict"] == "DUE" and res["issue"] == 1
    assert "balle est chez la flotte" in res["reason"]


def test_held_issue_goes_last():
    held = _issue(1, [_c("fmomo-ai", "2026-10-02T12:00:00Z"), _claim(OTHER, "2026-10-06T08:00:00Z")])
    free = _issue(2, [])
    res = rd.decide(_states(held, free), 7)
    assert res["issue"] == 2


# --- balle chez le validateur (#21279) ----------------------------------------------

def test_waiting_validator_when_fleet_spoke_last_on_every_issue():
    fleet_last = [
        _issue(1, [_c("jsboige", "2026-09-20T10:00:00Z")]),
        _issue(2, [_c("jsboige", "2026-09-21T10:00:00Z")]),
        _issue(3, [_c("jsboige", "2026-09-22T10:00:00Z")]),
    ]
    res = rd.decide(_states(*fleet_last), 7)
    assert res["verdict"] == "WAITING-VALIDATOR"
    # l'attente la plus longue : le dernier message de flotte le plus ancien
    assert res["issue"] == 1


def test_waiting_validator_wins_over_a_due_window():
    # le tour de la lane est echu, mais la balle est chez le validateur muet.
    # La communication de flotte doit etre une LIVRAISON : depuis #21988/#22105
    # un [CLAIMED] seul ne compte pas, il ne rend donc pas la balle au validateur
    # (cf test_abandoned_claim_issue_comes_back_into_service).
    res = rd.decide(_states(_issue(1, [
        _claim(LANE, "2026-09-20T12:00:00Z"),
        _c("jsboige", "2026-09-25T12:00:00Z", "[DELIVERED] lane x -- PR #1"),
    ])), 7)
    assert res["verdict"] == "WAITING-VALIDATOR"


def test_never_served_issue_is_due_even_without_any_comment():
    # ni flotte ni validateur n'ont parle : la balle est libre, la lane sert
    res = rd.decide(_states(_issue(1, [])), 7)
    assert res["verdict"] == "DUE" and res["issue"] == 1


def test_due_kept_when_validator_spoke_last_on_one_issue():
    fleet_last = [
        _issue(1, [_c("jsboige", "2026-09-20T10:00:00Z")]),
        _issue(2, [_c("jsboige", "2026-09-21T10:00:00Z")]),
        _issue(3, [_c("jsboige", "2026-09-22T10:00:00Z"), _c("fmomo-ai", "2026-09-23T10:00:00Z")]),
    ]
    res = rd.decide(_states(*fleet_last), 7)
    assert res["verdict"] == "DUE" and res["issue"] == 3


def test_waiting_since_is_the_last_fleet_comment():
    st = rd.assess_issue(_issue(1, [_c("jsboige", "2026-09-20T10:00:00Z")]), LANE, NOW)
    assert st["waiting_since"] == "2026-09-20T10:00:00Z"


def test_waiting_since_falls_back_to_creation_when_fleet_never_spoke():
    payload = _issue(1, [_c("fmomo-ai", "2026-09-20T10:00:00Z")])
    payload["createdAt"] = "2026-09-01T08:00:00Z"
    st = rd.assess_issue(payload, LANE, NOW)
    assert st["waiting_since"] == "2026-09-01T08:00:00Z"


# --- run / main ----------------------------------------------------------------------

def test_run_with_injected_fetchers():
    issues = {7: _issue(7, [_c("fmomo-ai", "2026-09-24T10:00:00Z")])}
    res = rd.run(LANE, 7, NOW, list_issues=lambda: [{"number": 7}], fetch_issue=issues.__getitem__)
    assert res["verdict"] == "DUE" and res["issue"] == 7 and res["lane"] == LANE


def test_main_rc_contract(monkeypatch, capsys):
    monkeypatch.setattr(rd, "run", lambda *a, **k: {"verdict": "DUE", "issue": 7, "reason": "r", "issues": []})
    assert rd.main(["--lane", LANE]) == 1
    monkeypatch.setattr(rd, "run", lambda *a, **k: {"verdict": "OK", "issue": 7, "reason": "r", "issues": []})
    assert rd.main(["--lane", LANE]) == 0

    def boom(*a, **k):
        raise subprocess.CalledProcessError(1, ["gh"])
    monkeypatch.setattr(rd, "run", boom)
    assert rd.main(["--lane", LANE]) == 2
    assert "UNKNOWN" in capsys.readouterr().out


def test_main_rc_zero_and_wait_line_while_validator_is_silent(monkeypatch, capsys):
    payload = {"verdict": "WAITING-VALIDATOR", "issue": 7, "reason": "r",
               "issues": [{"number": 7, "title": "recette 7", "validator": "fmomo-ai",
                           "waiting_since": "2026-10-01T10:00:00Z",
                           "lane_visit_age_days": None, "ball_in_fleet_court": False,
                           "held_by": []}]}
    monkeypatch.setattr(rd, "run", lambda *a, **k: payload)
    assert rd.main(["--lane", LANE]) == 0
    out = capsys.readouterr().out
    assert "WAITING-VALIDATOR #7 depuis 2026-10-01T10:00:00Z" in out
    assert "DUE" not in out  # le verdict ne nomme pas d'issue a servir


# --- registre des destinataires (--board, demande user 2026-11-16) ---------------

_BODY_REG = ("# Recette\n\nDestinataires : Frederic (MOA externe) ; Odile (MOA externe)\n"
             "Transmission : 2026-11-16\n")


def test_declared_recipients_split_bold_and_absent():
    assert rd.declared_recipients(_BODY_REG) == ["Frederic (MOA externe)", "Odile (MOA externe)"]
    assert rd.declared_recipients("**Destinataires** : Pierre (MOA externe)") == ["Pierre (MOA externe)"]
    assert rd.declared_recipients("Destinataires : A ;; B ; ") == ["A", "B"]
    assert rd.declared_recipients("pas de ligne") == []


def test_transmission_counts_only_a_dated_value():
    assert rd.transmitted_on(rd.declared_transmission(_BODY_REG)) == "2026-11-16"
    assert rd.transmitted_on("2026-09-24 (SMS)") == "2026-09-24"
    assert rd.transmitted_on("a faire par le mainteneur") is None
    assert rd.transmitted_on("à confirmer, envoyé vers 2026-11-01") is None
    assert rd.declared_transmission("pas de ligne") is None


def test_assess_issue_carries_the_registry_fields():
    st = rd.assess_issue(_issue(1, [], body=_BODY_REG), LANE, NOW)
    assert st["recipients"] == ["Frederic (MOA externe)", "Odile (MOA externe)"]
    assert st["transmission"] == "2026-11-16" and st["transmitted_on"] == "2026-11-16"


def _state(**kw):
    base = {"recipients": ["Pierre"], "transmitted_on": "2026-09-01", "ball_in_fleet_court": False,
            "ball_with_validator": True, "last_validator_comment": None,
            "waiting_since": "2026-10-01T12:00:00Z"}
    base.update(kw)
    return base


def test_board_alerts_name_who_owes_the_gesture():
    # muet depuis 5 j : sous le seuil de 14 j, aucune alerte
    assert rd.board_alerts(_state(), NOW) == []
    assert rd.board_alerts(_state(recipients=[]), NOW)[0].startswith("DESTINATAIRES NON DECLARES")
    assert rd.board_alerts(_state(transmitted_on=None), NOW) == ["A TRANSMETTRE (mainteneur)"]
    due = rd.board_alerts(_state(ball_in_fleet_court=True, ball_with_validator=False,
                                 last_validator_comment="2026-10-04T12:00:00Z"), NOW)
    assert due == ["REPONSE DUE PAR LA FLOTTE depuis 2.0 j"]
    silent = rd.board_alerts(_state(waiting_since="2026-09-01T12:00:00Z"), NOW)
    assert silent and silent[0].startswith("DESTINATAIRE MUET depuis 35.0 j")


def test_board_never_calls_silent_a_recipient_who_never_got_the_link():
    st = _state(transmitted_on=None, waiting_since="2026-08-01T12:00:00Z")
    assert rd.board_alerts(st, NOW) == ["A TRANSMETTRE (mainteneur)"]


def test_run_board_sorts_and_summarises():
    issues = {
        9: _issue(9, [_c("jsboige", "2026-10-01T10:00:00Z"), _c("fmomo-ai", "2026-10-03T10:00:00Z")],
                  body=_BODY_REG),
        4: _issue(4, [_c("jsboige", "2026-10-05T10:00:00Z")],
                  body="Destinataires : Tiago\nTransmission : a faire\n"),
    }
    board = rd.run_board(NOW, list_issues=lambda: [{"number": 9}, {"number": 4}],
                         fetch_issue=lambda n: issues[n])
    assert [st["number"] for st in board["issues"]] == [4, 9]
    assert board["verdict"] == "FLEET-REPLY-DUE" and board["fleet_reply_due"] == [9]
    assert board["to_transmit"] == [4] and board["silent"] == []


def test_main_board_rc_and_lane_requirement(monkeypatch, capsys):
    clean = {"verdict": "OK", "fleet_reply_due": [], "to_transmit": [], "silent": [],
             "silence_days": 14.0, "issues": []}
    monkeypatch.setattr(rd, "run_board", lambda *a, **k: clean)
    assert rd.main(["--board"]) == 0
    assert "BOARD: 0 issue(s)" in capsys.readouterr().out
    monkeypatch.setattr(rd, "run_board", lambda *a, **k: dict(clean, fleet_reply_due=[9]))
    assert rd.main(["--board"]) == 1

    def boom(*a, **k):
        raise subprocess.CalledProcessError(1, ["gh"])
    monkeypatch.setattr(rd, "run_board", boom)
    assert rd.main(["--board"]) == 2
    assert "UNKNOWN" in capsys.readouterr().out
    try:
        rd.main([])
    except SystemExit as exc:
        assert exc.code == 2
    else:
        raise AssertionError("--lane absent hors --board doit echouer")
