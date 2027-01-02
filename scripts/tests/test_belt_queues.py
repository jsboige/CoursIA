#!/usr/bin/env python3
"""Tests for ``scripts/coordination/belt_queues.py`` -- the central belt draw.

The assignment of issues to lanes is the coordinator's judgment; the organ only
prepares the board and measures afterwards. The tests pin: the family key and the
needs hints shown on the board, the plate measurement (a dispatch claim alone does
not empty a plate, a hand-back or a closed issue does), the board excluding issues
still on a plate, the weekly recette line, and ``record`` refusing an issue given
to two lanes. Never calls ``gh``.
Run: python -m pytest scripts/tests/test_belt_queues.py
"""
from __future__ import annotations

import json
import subprocess
import sys
from datetime import datetime, timezone
from pathlib import Path

import pytest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "coordination"))

import belt_queues as bq  # noqa: E402

NOW = datetime(2026, 10, 6, 13, 43, tzinfo=timezone.utc)
A, B = "myia-po-2023:CoursIA", "myia-po-2027:CoursIA-2"


def _pick(n, title="t", body="", labels=None, genre="docs", delivered=None, claimed=None,
          created="2026-09-01T00:00:00Z"):
    return {"number": n, "title": title, "body": body, "labels": labels or [], "genre": genre, "idle": 0,
            "last_delivery_stamp": delivered, "last_claim_stamp": claimed, "created_at": created}


def _payload(n, comments=(), state="OPEN"):
    return {"number": n, "state": state, "comments": list(comments)}


def _mark(lane, at, marker="CLAIMED"):
    return {"author": {"login": "jsboige"}, "createdAt": at, "body": f"[{marker}] lane {lane} -- x", "url": "u"}


# --- board hints ------------------------------------------------------------------

def test_family_prefers_notebook_series_path():
    p = _pick(1, "[Lean] x", "voir MyIA.AI.Notebooks/SymbolicAI/Lean/Lean-7.ipynb")
    assert bq.family_of(p) == "SymbolicAI/Lean"


def test_family_falls_back_to_title_tag_then_label_then_genre():
    assert bq.family_of(_pick(1, "[ICT] Jambe C3")) == "ICT"
    assert bq.family_of(_pick(1, "plain", labels=[{"name": "lean"}])) == "lean"
    assert bq.family_of(_pick(1, "plain", genre="ci")) == "ci"


def test_needs_detects_vision_and_local_vllm():
    assert bq.needs_of(_pick(1, "QA visuel des slides")) == ["vision"]
    assert bq.needs_of(_pick(1, "x", "appel a 192.168.0.47:5002")) == ["vllm-local"]


def test_visit_age_uses_belt_stamps_not_updated_at():
    p = _pick(1, delivered="2026-09-30T13:43:00Z", claimed="2026-10-02T13:43:00Z")
    assert bq.visit_age_days(p, NOW) == 4.0
    assert bq.visit_age_days(_pick(2, created="2026-09-26T13:43:00Z"), NOW) == 10.0


def test_groups_keep_belt_order_of_first_member():
    groups = bq.group_picks([_pick(1, "[X] a"), _pick(2, "[Y] b"), _pick(3, "[X] c")], NOW)
    assert [g["family"] for g in groups] == ["X", "Y"]
    assert [it["number"] for it in groups[0]["items"]] == [1, 3]


# --- plates -----------------------------------------------------------------------

PREV = {"assigned_at": "2026-10-06T09:43:00Z", "lanes": {
    A: {"arc": "X", "queue": [{"number": 10}, {"number": 11}]},
    B: {"arc": "Y", "queue": [{"number": 20}]},
}}


def test_plate_drops_handed_back_and_closed_issues():
    payloads = {10: _payload(10, [_mark(A, "2026-10-06T10:00:00Z"), _mark(A, "2026-10-06T11:00:00Z", "DELIVERED")]),
                11: _payload(11), 20: _payload(20, state="CLOSED")}
    plates = bq.measure_plates(PREV, payloads.__getitem__)
    assert [it["number"] for it in plates[A]["remaining"]] == [11]
    assert plates[B]["remaining"] == []


def test_dispatch_claim_alone_keeps_the_issue_on_the_plate():
    payloads = {10: _payload(10, [_mark(A, "2026-10-06T09:44:00Z")]), 11: _payload(11), 20: _payload(20)}
    plates = bq.measure_plates(PREV, payloads.__getitem__)
    assert [it["number"] for it in plates[A]["remaining"]] == [10, 11]


def test_hand_back_before_the_assignment_does_not_count():
    payloads = {10: _payload(10, [_mark(A, "2026-10-01T10:00:00Z", "RELEASED")]), 11: _payload(11), 20: _payload(20)}
    plates = bq.measure_plates(PREV, payloads.__getitem__)
    assert [it["number"] for it in plates[A]["remaining"]] == [10, 11]


def test_hand_back_by_another_lane_does_not_empty_my_plate():
    payloads = {10: _payload(10, [_mark(B, "2026-10-06T11:00:00Z", "DONE")]), 11: _payload(11), 20: _payload(20)}
    plates = bq.measure_plates(PREV, payloads.__getitem__)
    assert [it["number"] for it in plates[A]["remaining"]] == [10, 11]


def _delivered(lane, at, pr):
    return {"author": {"login": "jsboige"}, "createdAt": at,
            "body": f"[DELIVERED] lane {lane} -- PR #{pr}", "url": "u"}


def test_delivered_with_open_pr_keeps_the_issue_on_the_plate():
    # Meme lecture que recette_due.held_by (reducteur v2, #12386) : la PR est en
    # vol, la lane tient l'issue ; le board ne doit pas la croire rendue.
    payloads = {10: _payload(10, [_mark(A, "2026-10-06T10:00:00Z"), _delivered(A, "2026-10-06T11:00:00Z", 42)]),
                11: _payload(11), 20: _payload(20)}
    plates = bq.measure_plates(PREV, payloads.__getitem__, pr_states={42: "OPEN"})
    assert [it["number"] for it in plates[A]["remaining"]] == [10, 11]


@pytest.mark.parametrize("state", ["MERGED", "CLOSED"])
def test_delivered_with_merged_or_closed_pr_empties_the_plate(state):
    payloads = {10: _payload(10, [_mark(A, "2026-10-06T10:00:00Z"), _delivered(A, "2026-10-06T11:00:00Z", 42)]),
                11: _payload(11), 20: _payload(20)}
    plates = bq.measure_plates(PREV, payloads.__getitem__, pr_states={42: state})
    assert [it["number"] for it in plates[A]["remaining"]] == [11]


def test_reclaim_after_merged_delivery_keeps_the_issue_on_the_plate():
    payloads = {10: _payload(10, [_delivered(A, "2026-10-06T10:00:00Z", 42), _mark(A, "2026-10-06T11:00:00Z")]),
                11: _payload(11), 20: _payload(20)}
    plates = bq.measure_plates(PREV, payloads.__getitem__, pr_states={42: "MERGED"})
    assert [it["number"] for it in plates[A]["remaining"]] == [10, 11]


# --- board ------------------------------------------------------------------------

def test_board_hides_issues_still_on_a_plate_and_reports_recette():
    payloads = {10: _payload(10, [_mark(A, "2026-10-06T10:00:00Z", "DONE")]), 11: _payload(11),
                20: _payload(20, state="CLOSED")}
    belt = {"picks": [_pick(30, "[X] a"), _pick(11, "[X] old"), _pick(31, "[Z] b")]}

    def recette(lane):
        return {"verdict": "DUE", "issue": 17586} if lane == B else {"verdict": "OK", "issue": 17586}
    res = bq.board(belt, [A, B], PREV, NOW, fetch_issue=payloads.__getitem__, recette=recette)
    drawn = [it["number"] for g in res["families"] for it in g["items"]]
    assert drawn == [30, 31]
    assert [it["number"] for it in res["lanes"][A]["remaining"]] == [11]
    assert res["lanes"][B]["recette"]["verdict"] == "DUE"
    text = bq.render_board(res)
    assert "recette DUE #17586" in text and "1/2 rendues" in text


def test_board_without_previous_assignment():
    res = bq.board({"picks": [_pick(1, "[X] a")]}, [A], None, NOW)
    assert res["previous_at"] is None and res["lanes"][A]["assigned"] == 0


# --- parcage des EPICs Origami (#24373) ---------------------------------------
#
# Les EPICs Origami dont le pli suivant n'est pas deplie sont PARQUES : le
# tapis ne les sert plus aux lanes, et le tableau du coordinateur doit les
# montrer dans une rubrique dediee -- c'est la que le geste qui attend le
# coordinateur devient visible.


def test_board_affiche_les_epics_origami_parques():
    belt = {
        "picks": [_pick(30, "[X] a")],
        "origami_parking": {
            "measured": True,
            "reason": "mesure faite",
            "details": [
                {"epic": 19309, "parked": True, "next_pli": 4,
                 "reason": "tous les plis materialises sont termines",
                 "title": "[Epic] constellation causale"},
                {"epic": 18205, "parked": False,
                 "reason": "pli 2 ouvert et non livre",
                 "title": "[Epic Origami] geometrie differentielle"},
            ],
        },
    }
    res = bq.board(belt, [A], None, NOW)
    assert [it["number"] for it in res["origami_parked"]] == [19309]
    assert res["origami_parking"]["measured"] is True
    text = bq.render_board(res)
    assert "Origami en attente de depliage" in text
    assert "#19309" in text and "-- pli 4" in text
    assert "#18205" not in text  # un EPIC servi n'est pas dans la rubrique


def test_board_sans_mesure_origine_le_dit():
    """Pas de mesure = pas de parcage, et le tableau le dit."""
    res = bq.board({"picks": [_pick(30, "[X] a")]}, [A], None, NOW)
    assert res["origami_parked"] == []
    assert res["origami_parking"]["measured"] is False
    text = bq.render_board(res)
    assert "Origami en attente de depliage" in text
    assert "(non mesure" in text


# --- lectures impossibles (#23115) ------------------------------------------------
#
# Une issue illisible ne doit pas tuer le tableau : elle est NOMMEE, elle reste
# en assiette (fail-closed), et les autres items sont mesures. Avant la
# correction, le premier `gh issue view` en echec remontait jusqu'au `try` de
# `main` et le board entier etait perdu (`UNKNOWN: belt_queues injoignable`).


def _boom(number):
    raise subprocess.CalledProcessError(
        1, ["gh", "issue", "view", str(number)],
        stderr="Could not resolve to an Issue with the number of 11.\n",
    )


def test_une_issue_illisible_ne_tue_pas_la_mesure():
    payloads = {10: _payload(10), 20: _payload(20)}

    def fetch(n):
        if n == 11:
            _boom(n)
        return payloads[n]

    plates = bq.measure_plates(PREV, fetch)
    # l'issue illisible reste en assiette (fail-closed) et n'est pas comptee rendue
    assert [it["number"] for it in plates[A]["remaining"]] == [10, 11]
    assert [it["number"] for it in plates[B]["remaining"]] == [20]
    assert [i["number"] for i in plates[A]["unreadable"]] == [11]
    assert "rc=1" in plates[A]["unreadable"][0]["error"]


def test_le_board_nomme_les_issues_illisibles_et_affiche_le_reste():
    payloads = {10: _payload(10), 20: _payload(20)}

    def fetch(n):
        if n == 11:
            _boom(n)
        return payloads[n]

    belt = {"picks": [_pick(30, "[X] a"), _pick(31, "[Z] b")]}
    res = bq.board(belt, [A, B], PREV, NOW, fetch_issue=fetch)
    assert [(i["lane"], i["number"]) for i in res["unreadable"]] == [(A, 11)]
    # le reste du tableau est bien mesure
    assert [it["number"] for g in res["families"] for it in g["items"]] == [30, 31]
    assert [it["number"] for it in res["lanes"][A]["remaining"]] == [10, 11]
    text = bq.render_board(res)
    assert "#11" in text and "Lectures impossibles" in text
    assert "myia-po-2023:CoursIA" in text


def test_un_echec_de_recette_ne_tue_pas_le_tableau():
    payloads = {10: _payload(10), 11: _payload(11), 20: _payload(20)}

    def recette(lane):
        if lane == B:
            _boom(0)
        return {"verdict": "OK", "issue": 17586}

    res = bq.board({"picks": [_pick(30, "[X] a")]}, [A, B], PREV, NOW,
                    fetch_issue=payloads.__getitem__, recette=recette)
    assert res["lanes"][B]["recette"]["verdict"] == "UNKNOWN"
    assert res["lanes"][A]["recette"]["verdict"] == "OK"
    assert [(i["kind"], i["lane"]) for i in res["unreadable"]] == [("recette", B)]


def test_le_board_signale_une_assiette_entierement_illisible(tmp_path, capsys, monkeypatch):
    belt = tmp_path / "belt.json"
    belt.write_text(json.dumps({"picks": [_pick(30, "[X] a")]}), encoding="utf-8")
    prev = tmp_path / "prev.json"
    prev.write_text(json.dumps({"assigned_at": "2026-10-06T09:43:00Z",
                                "lanes": {A: {"arc": "X", "queue": [{"number": 10}]}}}),
                    encoding="utf-8")
    monkeypatch.setattr(bq, "gh_issue_state", _boom)
    rc = bq.main(["board", "--belt-json", str(belt), "--previous", str(prev), "--no-recette"])
    out = capsys.readouterr().out
    assert rc == 2
    assert "UNKNOWN" in out and "#10" in out


def test_le_board_survit_a_une_issue_illisible(tmp_path, capsys, monkeypatch):
    belt = tmp_path / "belt.json"
    belt.write_text(json.dumps({"picks": [_pick(30, "[X] a")]}), encoding="utf-8")
    prev = tmp_path / "prev.json"
    prev.write_text(json.dumps({"assigned_at": "2026-10-06T09:43:00Z",
                                "lanes": {A: {"arc": "X", "queue": [{"number": 10}]},
                                          B: {"arc": "Y", "queue": [{"number": 20}]}}}),
                    encoding="utf-8")

    def fetch(n):
        if n == 10:
            _boom(n)
        return _payload(n)

    monkeypatch.setattr(bq, "gh_issue_state", fetch)
    rc = bq.main(["board", "--belt-json", str(belt), "--previous", str(prev), "--no-recette"])
    out = capsys.readouterr().out
    assert rc == 0
    assert "#10" in out and "Lectures impossibles" in out
    assert "myia-po-2027:CoursIA-2" in out


# --- record -------------------------------------------------------------------------

def test_record_stamps_and_keeps_order_and_arc():
    belt = {"picks": [_pick(5, "[X] a"), _pick(6, "[X] b")]}
    rec = bq.record({"lanes": {A: {"arc": "X progressif", "queue": [6, 5]}}}, belt, NOW)
    assert rec["assigned_at"] == "2026-10-06T13:43:00Z"
    assert [it["number"] for it in rec["lanes"][A]["queue"]] == [6, 5]
    assert rec["lanes"][A]["queue"][0]["family"] == "X" and rec["lanes"][A]["arc"] == "X progressif"


def test_record_refuses_an_issue_given_to_two_lanes():
    with pytest.raises(ValueError):
        bq.record({"lanes": {A: {"queue": [5]}, B: {"queue": [5]}}}, None, NOW)


# --- FILE PROFONDE (T3-c seconde moitie, D.4 point 3) ---------------------
#
# Un grain hors du tirage n'est JAMAIS refuse (mandat du 30/11 : deux refus
# seulement). Il est ANNOTE au regard des flux declares : couvert, averti,
# ou non mesure.

def _declaration(**surcharge):
    d = {"part": 15, "part_pct": 0.15, "echeance": "2027-01-31",
         "lane": "myia-ai-01:CoursIA", "expire": False}
    d.update(surcharge)
    return d


def test_hors_tirage_avec_flux_declare_est_enregistre_et_annote():
    belt = {"picks": [_pick(5, "[X] a")]}
    rec = bq.record({"lanes": {A: {"queue": [5, 99]}}}, belt, NOW,
                    declarations_flux={99: _declaration()})
    assert [it["number"] for it in rec["lanes"][A]["queue"]] == [5, 99]
    assert rec["hors_tirage"] == [{"lane": A, "numero": 99,
                                   "etat": "flux declare", "part": 15,
                                   "echeance": "2027-01-31",
                                   "lane_flux": "myia-ai-01:CoursIA"}]
    assert "avertissements_flux" not in rec


def test_hors_tirage_sans_flux_avertit_sans_refuser():
    belt = {"picks": [_pick(5, "[X] a")]}
    rec = bq.record({"lanes": {A: {"queue": [99]}}}, belt, NOW,
                    declarations_flux={})
    assert rec["hors_tirage"][0]["etat"] == "sans flux declare"
    assert rec["avertissements_flux"][0]["number"] == 99
    assert "D.4 point 3" in rec["avertissements_flux"][0]["motif"]


def test_hors_tirage_flux_expire_avertit():
    belt = {"picks": [_pick(5, "[X] a")]}
    rec = bq.record({"lanes": {A: {"queue": [99]}}}, belt, NOW,
                    declarations_flux={99: _declaration(expire=True)})
    assert rec["hors_tirage"][0]["etat"] == "flux expire"
    assert rec["avertissements_flux"][0]["number"] == 99
    assert "expire le 2027-01-31" in rec["avertissements_flux"][0]["motif"]


def test_hors_tirage_non_mesure_ne_conclut_pas():
    belt = {"picks": [_pick(5, "[X] a")]}
    rec = bq.record({"lanes": {A: {"queue": [99]}}}, belt, NOW,
                    declarations_flux={}, flux_non_mesures=frozenset({99}))
    assert rec["hors_tirage"][0]["etat"] == "non mesuree"
    assert "avertissements_flux" not in rec


def test_sans_declarations_flux_le_comportement_est_inchange():
    belt = {"picks": [_pick(5, "[X] a")]}
    rec = bq.record({"lanes": {A: {"queue": [5, 99]}}}, belt, NOW)
    assert "hors_tirage" not in rec
    assert "avertissements_flux" not in rec


# --- L'EQUITE DU DISPATCH (mission du coordinateur du 19/11, cas #27338) -----
#
# La REPARTITION est un jugement (le coordinateur compose ses files), mais
# l'organe MESURE : il nomme les grains deja servis qu'une file place devant
# des issues jamais servies. Deux exceptions, nommees : le mandat explicite de
# la lane, et la correction en cours (le grain deja dans sa file).

def _belt(*specs):
    """Le tirage rapide : numero, visites, derniere visite (None = jamais)."""
    return {"grains": [{"numero": n, "titre": f"grain {n}", "visites": v,
                        "visites_total": v, "derniere_visite": d}
                       for n, v, d in specs]}


def test_le_dispatch_signale_une_racine_deja_servie():
    belt = _belt((27338, 8, "2026-11-19T12:00:00Z"),
                 *((n, 0, None) for n in range(1, 13)))
    assign = {"lanes": {A: {"arc": "x", "queue": [27338]}}}
    eq = bq.equite_dispatch(assign, belt)
    assert eq["mesure"] == "visites"
    assert eq["jamais_servies"] == 12
    assert [f["number"] for f in eq["signales"]] == [27338]
    assert eq["signales"][0]["exempt"] is False


def test_un_mandat_explicite_exempte_la_measure():
    belt = _belt((27338, 8, "2026-11-19T12:00:00Z"),
                 *((n, 0, None) for n in range(1, 13)))
    assign = {"lanes": {A: {"arc": "x", "queue": [27338], "mandate": "campagne NPS"}}}
    eq = bq.equite_dispatch(assign, belt)
    assert eq["signales"][0]["exempt"] is True
    assert eq["signales"][0]["raison"] == "campagne NPS"


def test_une_correction_en_cours_n_est_pas_penalisee():
    """Le grain deja dans la file de la lane : elle finit son travail."""
    belt = _belt((27338, 8, "2026-11-19T12:00:00Z"),
                 *((n, 0, None) for n in range(1, 13)))
    previous = {"lanes": {A: {"queue": [{"number": 27338}]}}}
    assign = {"lanes": {A: {"arc": "x", "queue": [27338]}}}
    eq = bq.equite_dispatch(assign, belt, previous)
    assert eq["signales"][0]["exempt"] is True
    assert "correction en cours" in eq["signales"][0]["raison"]


def test_sans_le_compte_de_visites_la_mesure_est_non_mesuree():
    """Le tapis lourd n'expose pas les visites : la mesure est NON MESUREE,
    pas une absence de violation."""
    belt = {"picks": [{"number": 1, "title": "t"}]}
    eq = bq.equite_dispatch({"lanes": {A: {"queue": [1]}}}, belt)
    assert eq["mesure"] == "non mesuree"
    assert eq["signales"] == []


def test_record_rend_la_mesure_d_equite():
    belt = _belt((27338, 8, "2026-11-19T12:00:00Z"),
                 *((n, 0, None) for n in range(1, 13)))
    assign = {"lanes": {A: {"arc": "x", "queue": [27338]}}}
    out = bq.record(assign, belt, NOW)
    assert out["equite"]["signales"][0]["number"] == 27338


def test_le_board_nomme_les_issues_jamais_servies():
    """Le tableau de decision montre l'equite du pool : les jamais servies
    d'abord. C'est ce que le coordinateur compose en lisant les files."""
    belt = _belt((27338, 8, "2026-11-19T12:00:00Z"),
                 *((n, 0, None) for n in range(1, 13)))
    res = bq.board(belt, [A], None, NOW)
    eq = res["equite_pool"]
    assert eq["mesure"] == "visites"
    assert len(eq["jamais"]) == 12
    assert eq["servies"][0]["number"] == 27338
    text = bq.render_board(res)
    assert "12 issue(s) jamais servie(s)" in text
    assert "#27338 (8x)" in text


def test_le_board_dit_que_l_equite_n_est_pas_mesuree():
    """Le tapis lourd n'expose pas les visites : le tableau le DIT, il ne
    laisse pas croire qu'aucune issue n'a jamais ete servie."""
    res = bq.board({"picks": [_pick(1)]}, [A], None, NOW)
    assert res["equite_pool"]["mesure"] == "non mesuree"
    assert "NON MESUREE" in bq.render_board(res)


# --- Claims et reservations (G5, #29540 T6) --------------------------------
#
# Deux premiers grains reclameables ; le reste de la file est une
# reservation inscrite dans le tirage, expiree apres 2 cycles sans PR.

def test_record_limite_la_file_aux_deux_premiers_et_reserve_le_reste():
    belt = {"picks": [_pick(n) for n in (5, 6, 7, 8)]}
    rec = bq.record({"lanes": {A: {"queue": [5, 6, 7, 8]}}}, belt, NOW)
    assert [it["number"] for it in rec["lanes"][A]["queue"]] == [5, 6]
    assert [(it["number"], it["cycles_sans_pr"])
            for it in rec["lanes"][A]["reservations"]] == [(7, 0), (8, 0)]
    assert "reservations_expirees" not in rec


def test_record_sans_reservation_porte_la_cle_vide():
    belt = {"picks": [_pick(5)]}
    rec = bq.record({"lanes": {A: {"queue": [5]}}}, belt, NOW)
    assert rec["lanes"][A]["reservations"] == []


def _horas_ago(n):
    from datetime import timedelta as _td
    return (NOW - _td(hours=n)).strftime("%Y-%m-%dT%H:%M:%SZ")


def _precedent_avec_reservation(numero, reserve_le):
    return {"lanes": {A: {"queue": [], "reservations": [
        {"number": numero, "title": "t", "family": None,
         "reserve_le": reserve_le}]}}}


def test_record_incremente_la_reservation_sans_pr_ouverte():
    belt = {"picks": [_pick(n) for n in (5, 6, 7)]}
    rec = bq.record({"lanes": {A: {"queue": [5, 6, 7]}}}, belt, NOW,
                    previous=_precedent_avec_reservation(7, _horas_ago(5)),
                    open_prs=[])
    assert rec["lanes"][A]["reservations"][0]["cycles_sans_pr"] == 1
    assert rec["lanes"][A]["reservations"][0]["reserve_le"] == _horas_ago(5)


def test_deux_records_a_cinq_minutes_n_avancent_rien():
    """Le compteur compte le temps ecoule, pas les appels a record."""
    belt = {"picks": [_pick(n) for n in (5, 6, 7)]}
    premier = bq.record({"lanes": {A: {"queue": [5, 6, 7]}}}, belt, NOW,
                        open_prs=[])
    from datetime import timedelta as _td
    rec = bq.record({"lanes": {A: {"queue": [5, 6, 7]}}}, belt,
                    NOW + _td(minutes=5), previous=premier, open_prs=[])
    assert rec["lanes"][A]["reservations"][0]["cycles_sans_pr"] == 0
    assert rec["lanes"][A]["reservations"][0]["reserve_le"] == \
        premier["lanes"][A]["reservations"][0]["reserve_le"]


def test_record_expire_une_reservation_a_deux_cycles_sans_pr():
    belt = {"picks": [_pick(n) for n in (5, 6, 7)]}
    rec = bq.record({"lanes": {A: {"queue": [5, 6, 7]}}}, belt, NOW,
                    previous=_precedent_avec_reservation(7, _horas_ago(8)),
                    open_prs=[])
    assert rec["lanes"][A]["reservations"] == []
    assert rec["reservations_expirees"][0]["number"] == 7
    assert rec["reservations_expirees"][0]["cycles_sans_pr"] == 2


def test_record_une_pr_ouverte_ne_fait_pas_pere_la_reservation():
    belt = {"picks": [_pick(n) for n in (5, 6, 7)]}
    pr = {"number": 42, "title": "fix(x,#7): travail",
          "body": "Grain: MED/tooling — lane %s — prev: MED/tooling #1\nSee #7" % A}
    rec = bq.record({"lanes": {A: {"queue": [5, 6, 7]}}}, belt, NOW,
                    previous=_precedent_avec_reservation(7, _horas_ago(9)),
                    open_prs=[pr])
    assert rec["lanes"][A]["reservations"][0]["cycles_sans_pr"] == 0
    assert "reservations_expirees" not in rec


def test_record_sans_lecture_des_prs_ne_fait_expiter_aucune_reservation():
    belt = {"picks": [_pick(n) for n in (5, 6, 7)]}
    rec = bq.record({"lanes": {A: {"queue": [5, 6, 7]}}}, belt, NOW,
                    previous=_precedent_avec_reservation(7, _horas_ago(9)),
                    open_prs=None)
    assert rec["lanes"][A]["reservations"][0]["reserve_le"] == _horas_ago(9)
    assert "reservations_expirees" not in rec


def test_jusqu_au_suspend_l_expiration_des_reservations():
    belt = {"picks": [_pick(n) for n in (5, 6, 7)]}
    rec = bq.record({"lanes": {A: {"queue": [5, 6, 7], "jusqu_au": "2027-01-10"}}},
                    belt, NOW,
                    previous=_precedent_avec_reservation(7, _horas_ago(12)),
                    open_prs=[])
    assert rec["lanes"][A]["reservations"][0]["number"] == 7
    assert rec["lanes"][A]["jusqu_au"] == "2027-01-10"
    assert "reservations_expirees" not in rec


# --- Les lecteurs lisent claims PUIS reservations ------------------------------

def test_grains_de_la_file_clame_puis_reserve():
    info = {"queue": [{"number": 1}], "reservations": [{"number": 2}]}
    assert [it["number"] for it in bq.grains_de_la_file(info)] == [1, 2]
    assert bq.grains_de_la_file({}) == []


def test_measure_plates_compte_claims_et_reservations():
    previous = {"assigned_at": "2026-10-06T10:00:00Z", "lanes": {A: {
        "arc": None, "queue": [{"number": 5}], "reservations": [{"number": 6}]}}}
    payloads = {5: _payload(5), 6: _payload(6)}
    plates = bq.measure_plates(previous, payloads.__getitem__)
    assert plates[A]["assigned"] == 2
    assert plates[A]["claims"] == 1 and plates[A]["reservations"] == 1
    assert [it["number"] for it in plates[A]["remaining"]] == [5, 6]


def test_lanes_en_file_porte_une_reservation():
    import tableau_flotte as tf
    draw = {"lanes": {A: {"queue": [{"number": 1}],
                          "reservations": [{"number": 2}]}}}
    assert tf.lanes_en_file(draw) == {1: A, 2: A}
