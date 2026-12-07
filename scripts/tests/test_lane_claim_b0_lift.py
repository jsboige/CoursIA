#!/usr/bin/env python3
"""Témoin rejouable : le corpus RÉEL des `[OVERRIDE]` (#30280).

Le marqueur `[OVERRIDE] lane <lane>` porte DEUX actes distincts :

  - l'**ARBITRAGE** de claim (#10223) : le coordinateur attribue le grain à
    une lane et ferme les claims des autres ;
  - la **LEVÉE B.0** (CLAUDE.md §B.0) : le coordinateur lève une réserve de
    revue qu'il a lui-même posée, en tête d'un commentaire de PR.

L'organe lisait les deux comme un arbitrage epic-wide : une levée B.0
verrouillait alors la surface aux autres lanes (cas d'espèce #29963 : 7 h de
verrou sur la lane porteuse). La discrimination vit dans
`scripts/coordination/lift_grammar.py` (`est_levee_b0`) et est câblée dans l'organe
(#30137, mergée le 2026-12-03).

Ce témoin **épingle la discrimination sur le corpus réel** : les 12
commentaires `[OVERRIDE]` des 10 PRs ouvertes qui en portent un, corps
VERBATIM (fixture `fixtures/lane_claim_b0_lift/overrides.json`, mesuré le
2026-12-04 par `gh api repos/jsboige/CoursIA/issues/<n>/comments --paginate`).

Ce que `scripts/tests/test_lift_grammar.py` ne couvre PAS : il teste le
PRÉDICAT (`est_levee_b0`) isolément. Ici, on rejoue le **câblage complet** --
URL de surface (`/pull/`) -> prédicat -> absence d'événement de claim --, qui
est precisely ce qui peut régresser en silence (un lecteur qui cesse de
porter `html_url`, un mapping qui passe de `html_url` à `url`).

La classification attendue est **épinglée** (table `ATTENDU`), pas
redérivée : le témoin mesure une vérité, il ne la recalcule pas.

Run : python -m pytest scripts/tests/test_lane_claim_b0_lift.py -q
"""
import importlib.util
import json
import re
import sys
from pathlib import Path

TESTS = Path(__file__).resolve().parent
SCRIPTS = TESTS.parent
sys.path.insert(0, str(SCRIPTS))

import check_lane_claim as clc  # noqa: E402

_SPEC = importlib.util.spec_from_file_location(
    "claim_grammar", SCRIPTS / "coordination" / "claim_grammar.py"
)
cg = importlib.util.module_from_spec(_SPEC)
sys.modules.setdefault("claim_grammar", cg)
_SPEC.loader.exec_module(cg)

FIXTURE = TESTS / "fixtures" / "lane_claim_b0_lift" / "overrides.json"

# La VÉRITÉ mesurée, épinglée par (PR, id du commentaire). 11 levées B.0
# (surface PR + phrase de levée en tête) et 1 arbitrage de claim.
ATTENDU = {
    (27119, 6955092978): "LEVEE",
    (27119, 7138955058): "LEVEE",
    (29050, 7305942481): "LEVEE",
    (29328, 7372897895): "LEVEE",
    (29450, 7366693892): "LEVEE",
    (29539, 7367080489): "LEVEE",
    (29586, 7287934788): "LEVEE",
    (29593, 7348710023): "LEVEE",
    (29709, 7364363127): "LEVEE",
    (29731, 7355662374): "LEVEE",
    (29963, 7367467258): "LEVEE",
    (29963, 7387831488): "ARBITRAGE",
}

_OVERRIDE = re.compile(r"(?m)^[#>*+\-\s]*\[\s*OVERRIDE\s*\]")


def _corpus():
    return json.loads(FIXTURE.read_text(encoding="utf-8"))


def _identifiant(url):
    """L'identifiant du commentaire, extrait de son URL (`#issuecomment-N`)."""
    m = re.search(r"issuecomment-(\d+)", url or "")
    return int(m.group(1)) if m else None


def _overrides(pr):
    return [c for c in pr["comments"] if _OVERRIDE.search(c["body"])]


def _evenements(module, comment):
    return module._parse_claim_events(comment)


# --- le corpus ----------------------------------------------------------------

def test_le_corpus_attendu_est_complet():
    """Le fixture porte exactement les 12 [OVERRIDE] mesurés, rien de plus."""
    vus = {}
    for pr in _corpus():
        for c in _overrides(pr):
            vus[(pr["number"], _identifiant(c["url"]))] = c
    assert set(vus) == set(ATTENDU), (
        f"corpus desaccordé : {sorted(set(vus) ^ set(ATTENDU))}"
    )
    assert sum(1 for v in ATTENDU.values() if v == "LEVEE") == 11
    assert sum(1 for v in ATTENDU.values() if v == "ARBITRAGE") == 1


# --- la discrimination, sur le corpus réel ------------------------------------

def test_levee_b0_ne_produit_aucun_evenement_de_claim():
    """Les 11 levées B.0 du corpus ne produisent AUCUN événement de claim."""
    for pr in _corpus():
        for c in _overrides(pr):
            cle = (pr["number"], _identifiant(c["url"]))
            if ATTENDU[cle] != "LEVEE":
                continue
            events = _evenements(clc, c)
            assert events == [], (
                f"la levée B.0 de #{cle[0]} (commentaire {cle[1]}) a produit "
                f"{len(events)} événement(s) de claim : {[e.get('marker') for e in events]}"
            )


def test_arbitrage_reste_un_arbitrage():
    """L'arbitrage du corpus reste un arbitrage (il attribue et ferme)."""
    trouve = False
    for pr in _corpus():
        for c in _overrides(pr):
            cle = (pr["number"], _identifiant(c["url"]))
            if ATTENDU[cle] != "ARBITRAGE":
                continue
            trouve = True
            events = _evenements(clc, c)
            assert len(events) == 1, f"l'arbitrage a produit {len(events)} événements"
            ev = events[0]
            assert ev.get("action") == "override"
            assert ev.get("marker") == "OVERRIDE"
            assert ev.get("lane") == "myia-po-2024:CoursIA-2"
    assert trouve, "le corpus ne porte plus l'arbitrage épinglé"


def test_le_reducteur_ne_voit_que_l_arbitrage():
    """Sur #29963, le seul claim actif est celui de l'arbitrage -- pas celui de la levée."""
    pr = next(p for p in _corpus() if p["number"] == 29963)
    events = clc._sort_events({"number": 29963, "comments": pr["comments"]})
    active, unattributed = clc.compute_active_claims(events, pr_states=None)
    assert "myia-ai-01:CoursIA" not in active, (
        "la levée B.0 a produit un claim du coordinateur"
    )
    assert "myia-po-2024:CoursIA-2" in active, (
        "l'arbitrage n'a pas produit son claim"
    )
    assert not unattributed, f"événements orphelins : {unattributed}"


def test_levee_b0_ne_ferme_pas_le_claim_d_une_autre_lane():
    """Une levée B.0 ne ferme pas le claim d'une lane tierce."""
    pr = next(p for p in _corpus() if p["number"] == 29963)
    levee = next(c for c in pr["comments"]
                 if _identifiant(c["url"]) == 7367467258)
    tiers = {
        "body": "[CLAIMED] lane myia-po-2026:CoursIA-3 -- retouche du carnet\n",
        "createdAt": "2026-12-03T03:00:00Z",
        "url": "https://github.com/jsboige/CoursIA/pull/29963#issuecomment-1",
        "author": {"login": "myia-po-2026"},
    }
    comments = [tiers, levee]
    events = clc._sort_events({"number": 29963, "comments": comments})
    active, _ = clc.compute_active_claims(events, pr_states=None)
    assert "myia-po-2026:CoursIA-3" in active, (
        "la levée B.0 a fermé le claim de la lane porteuse"
    )
    assert "myia-ai-01:CoursIA" not in active


# --- formes complémentaires (synthétiques) ------------------------------------

def test_clause_paths_garde_un_arbitrage():
    """Une clause `paths:` est la forme d'arbitrage EXPLICITE : elle gagne."""
    body = (
        "[OVERRIDE] lane myia-po-2024:CoursIA-2 -- paths: docs/**\n"
        "\nJe lève la réserve de jsboige.\n"
    )
    comment = {
        "body": body,
        "createdAt": "2026-12-03T04:17:03Z",
        "url": "https://github.com/jsboige/CoursIA/pull/29963#issuecomment-2",
        "author": {"login": "myia-ai-01"},
    }
    events = _evenements(clc, comment)
    assert len(events) == 1 and events[0].get("lane") == "myia-po-2024:CoursIA-2", (
        "la clause paths: a été ignorée"
    )


def test_la_surface_et_la_forme_priment_sur_l_auteur():
    """La discrimination est FORME + SURFACE, pas identité d'auteur.

    Contrat mesuré du canon fusionné (`scripts/coordination/lift_grammar.py`) : surface PR,
    absence de clause `paths:`, phrase de levée en tête. L'AUTEUR n'en fait
    pas partie -- un `[OVERRIDE]` posté sous l'identité partagée `jsboige`,
    sur une PR, avec une phrase de levée en tête, est donc lu comme une levée
    (aucun effet de claim).

    ASYMÉTRIE MESURÉE (à arbitrer par le coordinateur, cf. #30280) : l'organe
    B.0, lui, refuse un `[OVERRIDE]` de `jsboige` comme levée (ce n'est pas un
    siège de levée). Un arbitrage posté sous cette identité ET portant une
    phrase de levée n'est donc pas enacté par l'organe de claims. La fenêtre
    est étroite : identité partagée + vocabulaire de levée + bénéficiaire
    cross-lane.
    """
    body = (
        "[OVERRIDE] lane myia-po-2024:CoursIA-2\n"
        "\nJe lève la réserve de jsboige.\n"
    )
    comment = {
        "body": body,
        "createdAt": "2026-12-03T04:17:03Z",
        "url": "https://github.com/jsboige/CoursIA/pull/29963#issuecomment-3",
        "author": {"login": "jsboige"},
    }
    events = _evenements(clc, comment)
    assert events == [], (
        "la discrimination ignore l'auteur : surface PR + phrase de levée en "
        "tête = levée, quel que soit l'auteur"
    )


def test_surface_issue_garde_un_arbitrage():
    """Un arbitrage vit sur l'ISSUE : la surface prime sur la phrase."""
    body = (
        "[OVERRIDE] lane myia-po-2024:CoursIA-2\n"
        "\nJe lève la réserve de jsboige.\n"
    )
    comment = {
        "body": body,
        "createdAt": "2026-12-03T04:17:03Z",
        "url": "https://github.com/jsboige/CoursIA/issues/29963#issuecomment-4",
        "author": {"login": "myia-ai-01"},
    }
    events = _evenements(clc, comment)
    assert len(events) == 1 and events[0].get("lane") == "myia-po-2024:CoursIA-2", (
        "un arbitrage posé sur une issue a été reclassé en levée"
    )


# --- parité avec le jumeau pur -------------------------------------------------

def test_parite_organe_et_jumeau_sur_le_corpus():
    """L'organe et le jumeau `coordination/claim_grammar.py` classifient pareil."""
    for pr in _corpus():
        for c in _overrides(pr):
            cle = (pr["number"], _identifiant(c["url"]))
            organe = [(e.get("marker"), e.get("lane")) for e in _evenements(clc, c)]
            jumeau = [(e.get("marker"), e.get("lane")) for e in _evenements(cg, c)]
            assert organe == jumeau, f"divergence sur #{cle[0]} (commentaire {cle[1]})"
