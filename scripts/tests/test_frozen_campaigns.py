"""Tests unitaires du module partage frozen_campaigns (#17040).

Le module est charge par importlib (meme convention que
test_check_adjoint_prevalidation et test_merge_ready) : aucun reseau, aucun gh.

Etat depuis le 2026-12-11 : aucun parapluie gele. #13410 (campagne densite
carnets) a ete ROUVERT par decision user du 2026-10-07, #11601 (densite QC
round 2) par decision user relevee le 2026-12-11 (#11601 c.7623857030). Plus
aucune donnee de production n'exerce le gel : toute sa mecanique (citation au
titre ou au body, exemption de redressement, gel par prefixe de branche,
levee par campagne autorisee) est couverte par des donnees injectees -- le
parapluie fictif ``PARAPLUIE_FICTIF`` et ``_simulated_veto`` -- pour que le
prochain veto herite d'un mecanisme prouve.
"""

import contextlib
import importlib.util
import sys
from pathlib import Path

import pytest

HERE = Path(__file__).resolve().parent
MODULE_PATH = HERE.parent / "coordination" / "frozen_campaigns.py"
_spec = importlib.util.spec_from_file_location("frozen_campaigns_under_test", MODULE_PATH)
fc = importlib.util.module_from_spec(_spec)
sys.modules["frozen_campaigns_under_test"] = fc
_spec.loader.exec_module(fc)

# Parapluie FICTIF (aucune issue de ce numero) gele sous le veto effectif #17040 :
# le gel se prouve sur une donnee injectee, jamais sur un parapluie de
# production -- un degel ne doit plus casser la preuve de la mecanique.
PARAPLUIE_FICTIF = "90001"
VETO = "17040"
RAISON_FICTIVE = f"frozen:#{PARAPLUIE_FICTIF}(veto #{VETO})"


@pytest.fixture
def parapluie_fictif(monkeypatch):
    """Gele le seul parapluie fictif, le temps du test."""
    monkeypatch.setattr(fc, "FROZEN_UMBRELLAS", {PARAPLUIE_FICTIF: VETO})


# Titres reels (2026-09-23/24) : les deux premiers reparent les degats d'une
# campagne gelee et citent le parapluie -- ils doivent rester mergeables.
REVERT_TITLE = (
    "revert(density,#17040): App-01-NQueens-Python + App-14b-ConnectFour "
    "restaures avant #17021 (remplissage sous veto)"
)
REDRESSEMENT_TITLE = (
    "fix(semanticweb,#17066): redressement critique de SW-04-SPARQL-CSharp "
    "-- reference de campagne"
)
FROZEN_TITLE = f"enrich(qc,#{PARAPLUIE_FICTIF}): densite fictive"
# Titre effectif d'une PR de la campagne densite QC round 2, releve sous le gel :
# la citation de #11601 ne gele plus depuis le 2026-12-11.
UNFROZEN_11601_TITLE = "enrich(qc,#11601): densite QC-Py-06b"
# Titre reel d'une PR de la campagne densite, releve avant la reouverture :
# la citation de #13410 ne gele plus depuis le 2026-10-07.
REOPENED_TITLE = "Densite Lab13-Web-Search-SOTA (#13410)"


def test_aucun_parapluie_gele_en_production():
    # Levee user relevee le 2026-12-11 : la definition de production est
    # vide, et une PR qui cite #11601 (titre ou body) n'est plus gelee.
    assert fc.FROZEN_UMBRELLAS == {}
    assert fc.frozen_umbrella_exclusion(UNFROZEN_11601_TITLE, None) is None
    assert fc.frozen_umbrella_exclusion("fix(x): ordinaire", "See #11601 (densite QC).") is None


def test_the_three_real_titles(parapluie_fictif):
    cite = f"See #{PARAPLUIE_FICTIF}"
    assert fc.frozen_umbrella_exclusion(REVERT_TITLE, cite) is None
    assert fc.frozen_umbrella_exclusion(REDRESSEMENT_TITLE, cite) is None
    assert fc.frozen_umbrella_exclusion(FROZEN_TITLE, None) == RAISON_FICTIVE


def test_13410_reopened_by_user_decision():
    # Reouverture user du 2026-10-07 : la citation du parapluie (titre OU
    # body) ne gele plus, et les relais wt/vibe-* non plus. Les lecons du
    # gel vivent au fil de #13410.
    assert fc.frozen_umbrella_exclusion(REOPENED_TITLE, None) is None
    assert fc.frozen_umbrella_exclusion("fix(x): ordinaire", "See #13410", None) is None
    assert (
        fc.frozen_umbrella_exclusion(
            "fix(search,g77): relocate 12 lectures", None, "wt/vibe-g77-search-26"
        )
        is None
    )


def test_prefix_number_not_matched(parapluie_fictif):
    # #900010 ne vaut pas #90001 -- le garde-fou (?!\d) couvre le parapluie
    # ET le numero du veto.
    assert fc.frozen_umbrella_exclusion("fix: #900010", "voir #900011") is None
    assert (
        fc.frozen_umbrella_exclusion("fix(x,#170400): titre", f"See #{PARAPLUIE_FICTIF}")
        is not None
    )


def test_exemption_is_title_only(parapluie_fictif):
    # Le mot redressement dans le BODY ne suffit pas : l'exemption se lit sur
    # le titre seul, sinon n'importe quelle PR de campagne s'exempterait en
    # ecrivant le mot dans son body.
    assert (
        fc.frozen_umbrella_exclusion(
            "fix(x): ordinaire", f"redressement, voir #{PARAPLUIE_FICTIF}"
        )
        is not None
    )


def test_exemption_is_case_insensitive(parapluie_fictif):
    cite = f"See #{PARAPLUIE_FICTIF}"
    assert fc.frozen_umbrella_exclusion("REVERT(density): restaures", cite) is None
    assert fc.frozen_umbrella_exclusion("Fix: REDRESSEMENT SW-4", cite) is None


def test_umbrella_in_body_freezes_despite_ordinary_title(parapluie_fictif):
    assert (
        fc.frozen_umbrella_exclusion(
            "fix(x): ordinaire", f"See #{PARAPLUIE_FICTIF} (densite fictive)."
        )
        == RAISON_FICTIVE
    )


# --- Mecanismes de relais, a donnees injectees ---------------------------------
#
# Depuis la reouverture de #13410, aucune donnee de production n'exerce le
# gel par prefixe de branche : on rejoue ici l'etat d'avant (13410 gele +
# relais wt/vibe-*, campagne autorisee 17636) pour garder le mecanisme prouve.

# Titre reel de #18283 (2026-09-28) : relais wt/vibe-* d'une campagne
# autorisee apres le veto, sans aucune citation de #13410.
RELEASED_TITLE = (
    "fix(prose,#17636): Tweety g2d -- 27 mesures d'artefact resorbees en "
    "prose markdown, 3 KEEP (recit fige PR #10450)"
)


@contextlib.contextmanager
def _simulated_veto():
    saved = (
        fc.FROZEN_UMBRELLAS,
        fc.FROZEN_BRANCH_PREFIXES,
        fc.BRANCH_PREFIX_RELEASES,
    )
    fc.FROZEN_UMBRELLAS = {"13410": "17040", PARAPLUIE_FICTIF: VETO}
    fc.FROZEN_BRANCH_PREFIXES = {"wt/vibe-": "13410"}
    fc.BRANCH_PREFIX_RELEASES = {"wt/vibe-": ("17636",)}
    try:
        yield
    finally:
        (
            fc.FROZEN_UMBRELLAS,
            fc.FROZEN_BRANCH_PREFIXES,
            fc.BRANCH_PREFIX_RELEASES,
        ) = saved


def test_branch_prefix_freezes_despite_exempt_title():
    # Les branches wt/vibe-* sont des relais de campagne : aucune exemption,
    # meme sur un titre de redressement.
    with _simulated_veto():
        assert (
            fc.frozen_umbrella_exclusion(REVERT_TITLE, None, "wt/vibe-g62-density-9")
            == "frozen:#13410(veto #17040,branch wt/vibe-*)"
        )


def test_authorized_campaign_title_releases_vibe_branch():
    with _simulated_veto():
        assert (
            fc.frozen_umbrella_exclusion(RELEASED_TITLE, "See #17636", "wt/vibe-g2d-tweety")
            is None
        )


def test_release_falls_when_a_frozen_umbrella_is_cited():
    # Le body cite la campagne gelee : la branche regele la PR.
    with _simulated_veto():
        assert (
            fc.frozen_umbrella_exclusion(RELEASED_TITLE, "suite de #13410", "wt/vibe-g2d-tweety")
            == "frozen:#13410(veto #17040,branch wt/vibe-*)"
        )


def test_release_is_title_only():
    # #17636 dans le body seul ne libere pas un relais muet.
    with _simulated_veto():
        assert (
            fc.frozen_umbrella_exclusion("Densite Lab13", "See #17636", "wt/vibe-g62-density-9")
            == "frozen:#13410(veto #17040,branch wt/vibe-*)"
        )


def test_release_needs_exact_campaign_number():
    with _simulated_veto():
        assert (
            fc.frozen_umbrella_exclusion("fix(prose,#176360): x", None, "wt/vibe-g2x")
            == "frozen:#13410(veto #17040,branch wt/vibe-*)"
        )
