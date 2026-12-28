#!/usr/bin/env python3
"""Temoign dedie : une `[OVERRIDE]` de levee B.0 ne produit AUCUN effet de claim (#30136).

`[OVERRIDE]` porte deux actes distincts : l'arbitrage de claim (une collision
tranchee par le coordinateur, sur l'ISSUE) et la levee B.0 (une reserve de
revue levee par le coordinateur, en tete d'un commentaire de PR). L'organe de
claims lisait les deux comme un arbitrage epic-wide : une levee bloquait alors
toute la surface aux autres lanes (5 PRs ouvertes au 03/12).

Ce test est DEDIE, et non un ajout a la fixture de parite
(`scripts/tests/fixtures/claim_grammar/batch.json`) : cette fixture ne
contient que des commentaires d'ISSUE (0 surface PR sur 287), donc la surface
PR -- celle qui porte les levees -- n'y est pas couverte.

Les deux corps sont VERBATIM, releves sur GitHub le 03/12/2026 :

  - #29593 : une levee reelle (`Reserve [Hermes] de clusterManager-Myia
    levee : ...`), dont la forme de levee est en LIGNE 3 -- c'est ce qui
    impose la fenetre de tete ;
  - #21224 : un arbitrage reel de collision, sur PR, qui doit CONSERVER son
    effet d'arbitrage.

Run: python -m pytest scripts/tests/test_lift_grammar.py -q
"""
import importlib.util
import sys
from pathlib import Path

TESTS = Path(__file__).resolve().parent
SCRIPTS = TESTS.parent
sys.path.insert(0, str(SCRIPTS))

import check_lane_claim as clc  # noqa: E402
import lift_grammar as lg  # noqa: E402

_SPEC = importlib.util.spec_from_file_location(
    "claim_grammar", SCRIPTS / "coordination" / "claim_grammar.py"
)
cg = importlib.util.module_from_spec(_SPEC)
sys.modules.setdefault("claim_grammar", cg)
_SPEC.loader.exec_module(cg)

# --- corps REELS (verbatim) -------------------------------------------------

LEVEE_REELLE_29593 = (
    "[OVERRIDE] lane myia-ai-01:CoursIA\n"
    "\n"
    "Réserve [Hermes] de clusterManager-Myia levée : le point 1 est résolu "
    "par la fusion de #29712 sous le numéro TRANCHE59 le 01/12 à 18:30Z, et "
    "le point 2 par la tête actuelle b040b737412.\n"
    "\n"
    "Relu à la tête b040b737412 : `substitute` compacte désormais tout argv "
    "par `drop_empty_pairs`, et `ctx` initialise `pr_body_file` à la chaîne "
    "vide ; sans corps de PR, le drapeau `--body-file` et son jeton vide "
    "sortent ensemble. Le corps est écrit dans un fichier sous `tmp/` et "
    "passé par chemin.\n"
)

ARBITRAGE_REEL_21224 = (
    "[OVERRIDE] lane myia-ai-01:CoursIA — arbitrage coordinateur de la "
    "collision #21224 / #21226 (même issue #21193, même carnet "
    "`Search-03-Informed-Python`).\n"
    "\n"
    "**Retenue : #21226.** Je ferme celle-ci sans merge. Motifs, lus sur les "
    "deux PRs à leurs têtes :\n"
)

URL_PR_29593 = "https://github.com/jsboige/CoursIA/pull/29593#issuecomment-7348710023"
URL_PR_21224 = "https://github.com/jsboige/CoursIA/pull/21224#issuecomment-6246768693"
URL_ISSUE = "https://github.com/jsboige/CoursIA/issues/30136#issuecomment-7378867187"


def _comment(body: str, url: str, login: str = "myia-ai-01",
             created_at: str = "2026-12-02T14:32:06Z") -> dict:
    """Un commentaire au format de transport de l'organe (`gh issue view`)."""
    return {"body": body, "createdAt": created_at,
            "author": {"login": login}, "url": url}


# --- le predicat, isole -----------------------------------------------------

def test_levee_reelle_est_reconnue_sur_surface_pr():
    assert lg.est_levee_b0(LEVEE_REELLE_29593, URL_PR_29593, None) is True


def test_le_predicat_est_fail_closed_sans_url():
    """Pas d'URL = surface inconnue = arbitrage conserve."""
    assert lg.est_levee_b0(LEVEE_REELLE_29593, "", None) is False


def test_le_predicat_est_fail_closed_hors_surface_pr():
    """Une ISSUE garde son effet d'arbitrage, meme avec une phrase de levee."""
    assert lg.est_levee_b0(LEVEE_REELLE_29593, URL_ISSUE, None) is False


def test_le_predicat_est_fail_closed_avec_une_clause_paths():
    """Une clause de portee est une decision d'arbitrage, jamais une levee."""
    assert lg.est_levee_b0(LEVEE_REELLE_29593, URL_PR_29593,
                           ["scripts/check_lane_claim.py"]) is False


def test_la_forme_de_levee_ne_tient_pas_les_faux_positifs():
    """Le vocabulaire est BORN : « releve », « cloture » ne sont pas des levees."""
    faux = "[OVERRIDE] lane myia-ai-01:CoursIA\n\nLe releve de cloture suit.\n"
    assert lg.est_levee_b0(faux, URL_PR_29593, None) is False


def test_la_phrase_doit_etre_dans_la_tete_du_commentaire():
    """Une phrase de levee en ligne 4 n'est pas une levee (fenetre mesuree)."""
    corps = ("[OVERRIDE] lane myia-ai-01:CoursIA\n\n"
             "Reservation du bloc.\n\nReserve levee par le coordinateur.\n")
    assert lg.est_levee_b0(corps, URL_PR_29593, None) is False


# --- l'organe et son jumeau pur ---------------------------------------------

def test_levee_reelle_ne_produit_aucun_evenement_de_claim():
    """AVANT le correctif, ce commentaire levait un claim epic-wide."""
    for module in (clc, cg):
        events = module._parse_claim_events(
            _comment(LEVEE_REELLE_29593, URL_PR_29593))
        assert events == [], module.__name__


def test_arbitrage_reel_conserve_son_evenement_de_claim():
    """L'arbitrage de collision reste un arbitrage : il garde son effet."""
    for module in (clc, cg):
        events = module._parse_claim_events(
            _comment(ARBITRAGE_REEL_21224, URL_PR_21224))
        assert len(events) == 1, module.__name__
        assert events[0].get("action") == "override", module.__name__
        assert events[0].get("lane") == "myia-ai-01:CoursIA", module.__name__


def test_le_reducteur_ne_voit_plus_de_claim_actif_apres_une_levee():
    """Fin de chaine : plus aucune lane active apres la seule levee."""
    for module in (clc, cg):
        events = module._parse_claim_events(
            _comment(LEVEE_REELLE_29593, URL_PR_29593))
        active, unattributed = module.compute_active_claims(events)
        assert active == {}, module.__name__
        assert unattributed == [], module.__name__


def test_le_reducteur_garde_le_claim_actif_apres_un_arbitrage():
    """Temoin fail-CLOSED : l'arbitrage continue de bloquer la surface."""
    for module in (clc, cg):
        events = module._parse_claim_events(
            _comment(ARBITRAGE_REEL_21224, URL_PR_21224))
        active, _ = module.compute_active_claims(events)
        assert list(active) == ["myia-ai-01:CoursIA"], module.__name__


def test_parite_organe_et_module_sur_la_surface_pr():
    """La fixture de parite n'a pas de surface PR : la parite s'y verifie ici."""
    cas = [
        (_comment(LEVEE_REELLE_29593, URL_PR_29593), None),
        (_comment(ARBITRAGE_REEL_21224, URL_PR_21224), None),
        (_comment(LEVEE_REELLE_29593, URL_ISSUE), None),
        (_comment("[OVERRIDE] lane myia-po-2026:CoursIA-2 -- paths: a.py\n",
                  URL_PR_29593), ["a.py"]),
    ]
    for comment, _ in cas:
        assert clc._parse_claim_events(comment) == cg._parse_claim_events(comment)
