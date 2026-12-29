#!/usr/bin/env python3
"""Les tests de la COUCHE DE DIAGNOSTIC des worktrees (#26364, tranche T7).

`scripts/ci/prune_worktree_diagnose.py` est le module PUR du diagnostic :
la COUCHE DE DECISION (l'ordre des predicats, le verdict de chacun, le motif
de chaque refus, la forme du statut rendu) y vit, et les LECTURES du monde
(git, disque, reseau) y sont INJECTEES.

Ces tests ne touchent donc ni disque ni reseau : ils posent un entrepot de
FAUX (`DiagnoseProbes`) et verifient ce que le module DECIDE. Ce qu'ils
prouvent :

  * un worktree PROPRE dont la PR est MERGED ou CLOSED est retirable ;
  * un worktree avec des COMMITS NON POUSSES est refuse, sauf si son HEAD
    est un ancetre de `origin/main` (artefact de bookkeeping) ;
  * un HEAD DETACHE est refuse par defaut, et retirable seulement par
    l'opt-in `include_detached_on_main`, avec son seuil d'age ;
  * une PR OUVERTE est refusee, et ne devient retirable qu'au-dela du
    seuil `max_pr_open_days`, avec archivage de sa tete ;
  * la FENETRE « agent vivant » refuse le retrait d'un contenu deja
    preserve quand l'activite est recente ;
  * un CHEMIN ILLISIBLE (age infini) ne protege rien : aucune activite
    n'est prouvable ;
  * une PR INDISPONIBLE (gh degrade) ne se confond jamais avec « pas de
    PR » : le refus se nomme `no_gh_unverifiable` ;
  * les ENTREES `None` (tete, motif de degradation, seuil) sont acceptees
    sans changer le contrat ;
  * une lecture INUTILE n'est pas faite : le module ne lit que ce dont un
    predicat a besoin ;
  * le module ne parle a PERSONNE : il n'importe ni `subprocess`, ni `os`,
    ni `shutil`, ni `pathlib`.

Run: python -m pytest scripts/tests/test_prune_worktree_diagnose.py
"""
from __future__ import annotations

import ast
import sys
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(REPO_ROOT / "scripts"))
sys.path.insert(0, str(REPO_ROOT / "scripts" / "ci"))

import prune_worktree_diagnose as pd  # noqa: E402
import prune_merged_worktrees as pmw  # noqa: E402


# --- l'entrepot de lectures FAUSSES ------------------------------------------


def _interdit(*args, **kwargs):
    """Une lecture qui ne doit JAMAIS etre faite dans ce test."""
    raise AssertionError("lecture inattendue : le predicat n'en a pas besoin")


def _info(**champs) -> dict:
    """L'etat d'un worktree, par defaut celui d'un worktree PROPRE."""
    base = dict(
        branch="feature/une-seule",
        ahead_count=0,
        untracked=[],
        blocking_untracked=[],
        tracked_modified=[],
        ignored_extra=[],
        ignored_cache=[],
        has_source_dirty=False,
        has_submodules=False,
        is_current=False,
        dead_registration=False,
        lane_owner=None,
    )
    base.update(champs)
    return base


def _probes(**lectures) -> pd.DiagnoseProbes:
    """Un entrepot de lectures FAUSSES ; chaque lecture estposable."""
    base = dict(
        get_worktree_info=lambda wt, courant: _info(),
        head_is_ancestor_of_main=lambda wt: False,
        is_untracked_artifact=lambda chemin: False,
        lookup_pr_for_branch=lambda branche, head_sha=None: None,
        lookup_pr_for_detached_head=lambda wt: None,
        remote_head_for_head=lambda wt, branche, head_sha: None,
        detached_head_is_on_main=lambda wt: False,
        recent_activity_age_hours=lambda wt: 1000.0,
        pr_open_age_days=lambda pr: None,
        content_delivered_by_patch_id=lambda wt: None,
        content_delivered_by_branch_patch_id=lambda wt: None,
        local_head_sha=lambda wt: "cafe1234",
        content_preserved_on_origin_branch=lambda wt, b, t, r: None,
    )
    base.update(lectures)
    return pd.DiagnoseProbes(**base)


def _pr(etat: str, numero: int = 4242, **champs) -> dict:
    """Une PR factice, comme la rendrait l'ancre REST."""
    base = dict(
        state=etat,
        number=numero,
        url="https://exemple.test/pr/%d" % numero,
        title="Une PR de test",
        created_at="2026-01-01T00:00:00Z",
    )
    base.update(champs)
    return base


def _diagnostiquer(probes: pd.DiagnoseProbes, **kwargs) -> pd.WorktreeStatus:
    """Le diagnostic, avec les arguments par defaut du contrat."""
    return pd.diagnose_worktree(
        "C:/ferme/wt", "C:/ferme/courant", probes=probes, **kwargs)


# --- la PR et les verdicts nommes --------------------------------------------


class TestVerdictsDePr:
    """Le predicat 3 (PR OUVERTE) et le predicat 4 (PR MERGED ou CLOSED)."""

    def test_pr_merged_retire_le_worktree_propre(self):
        probes = _probes(lookup_pr_for_branch=lambda b, head_sha=None: _pr("MERGED"))
        statut = _diagnostiquer(probes)
        assert statut.decision == "REMOVE"
        assert statut.refusal_reason is None
        assert statut.pr_state == "MERGED"
        assert statut.pr_number == 4242
        assert statut.pr_url.endswith("/4242")

    def test_pr_closed_retire_le_worktree_propre(self):
        probes = _probes(lookup_pr_for_branch=lambda b, head_sha=None: _pr("CLOSED"))
        statut = _diagnostiquer(probes)
        assert statut.decision == "REMOVE"
        assert statut.pr_state == "CLOSED"

    def test_pr_ouverte_refusee_avec_son_numero(self):
        probes = _probes(lookup_pr_for_branch=lambda b, head_sha=None: _pr("OPEN", 77))
        statut = _diagnostiquer(probes)
        assert statut.decision == "REFUSE"
        assert statut.refusal_reason == "pr_open:#77"
        assert statut.pr_state == "OPEN"
        assert statut.pr_number == 77

    def test_pr_ouverte_vieille_et_seuil_passe_devient_retirable(self):
        probes = _probes(
            lookup_pr_for_branch=lambda b, head_sha=None: _pr("OPEN"),
            pr_open_age_days=lambda pr: 40,
        )
        statut = _diagnostiquer(probes, max_pr_open_days=30)
        assert statut.decision == "REMOVE"
        assert statut.pr_open_archived is True
        assert statut.pr_open_age_days == 40

    def test_pr_ouverte_vieille_sans_seuil_refusee_comme_avant(self):
        probes = _probes(
            lookup_pr_for_branch=lambda b, head_sha=None: _pr("OPEN"),
            pr_open_age_days=lambda pr: 40,
        )
        statut = _diagnostiquer(probes)
        assert statut.decision == "REFUSE"
        assert statut.refusal_reason == "pr_open:#4242"
        assert statut.pr_open_archived is False

    def test_pr_ouverte_d_age_incalculable_refusee_meme_au_dela_du_seuil(self):
        probes = _probes(
            lookup_pr_for_branch=lambda b, head_sha=None: _pr("OPEN"),
            pr_open_age_days=lambda pr: None,
        )
        statut = _diagnostiquer(probes, max_pr_open_days=1)
        assert statut.decision == "REFUSE"
        assert statut.refusal_reason == "pr_open:#4242"

    def test_pr_ouverte_vieille_mais_agent_vivant_refusee(self):
        probes = _probes(
            lookup_pr_for_branch=lambda b, head_sha=None: _pr("OPEN"),
            pr_open_age_days=lambda pr: 40,
            recent_activity_age_hours=lambda wt: 1.0,
        )
        statut = _diagnostiquer(probes, max_pr_open_days=30)
        assert statut.decision == "REFUSE"
        assert statut.refusal_reason == "recent_activity:1.0h"
        assert statut.pr_open_archived is False

    def test_pr_resolue_par_la_tete_distante(self):
        """Le nom local ne porte pas la PR : la tete distante, si (#17771)."""
        def _branche(nom, head_sha=None):
            return _pr("MERGED") if nom == "origin/porteur" else None

        probes = _probes(
            lookup_pr_for_branch=_branche,
            remote_head_for_head=lambda wt, b, head_sha: "origin/porteur",
        )
        statut = _diagnostiquer(probes)
        assert statut.decision == "REMOVE"
        assert statut.pr_state == "MERGED"


class TestGardesDeProprete:
    """Les predicats 1, 1bis, 2a, 2b et les gardes de structure."""

    def test_commits_non_pousses_refuses(self):
        probes = _probes(
            get_worktree_info=lambda wt, courant: _info(ahead_count=2),
            lookup_pr_for_branch=lambda b, head_sha=None: _pr("MERGED"),
        )
        statut = _diagnostiquer(probes)
        assert statut.decision == "REFUSE"
        assert statut.refusal_reason == "unpushed_commits:2"
        assert statut.ahead_count == 2

    def test_commits_non_pousses_mais_ancetre_de_main_laisse_la_main(self):
        """L'artefact de bookkeeping (#20009) : le flot tranche apres."""
        probes = _probes(
            get_worktree_info=lambda wt, courant: _info(ahead_count=3),
            head_is_ancestor_of_main=lambda wt: True,
        )
        statut = _diagnostiquer(probes)
        assert statut.decision == "REMOVE"
        assert statut.content_on_main is True
        assert statut.content_on_main_by == "ancestor"

    def test_branche_main_refusee(self):
        probes = _probes(get_worktree_info=lambda wt, c: _info(branch="main"))
        statut = _diagnostiquer(probes)
        assert statut.decision == "REFUSE"
        assert statut.refusal_reason == "protected_branch:main"

    def test_branche_master_refusee(self):
        probes = _probes(get_worktree_info=lambda wt, c: _info(branch="master"))
        statut = _diagnostiquer(probes)
        assert statut.refusal_reason == "protected_branch:main"

    def test_worktree_courant_jamais_retire(self):
        probes = _probes(get_worktree_info=lambda wt, c: _info(is_current=True))
        statut = _diagnostiquer(probes)
        assert statut.decision == "SKIP_CURRENT"
        assert statut.is_current is True
        assert statut.refusal_reason == "current_worktree_not_removable"

    def test_sous_modules_refuses(self):
        probes = _probes(get_worktree_info=lambda wt, c: _info(has_submodules=True))
        statut = _diagnostiquer(probes)
        assert statut.decision == "REFUSE"
        assert statut.refusal_reason == "contains_submodules"
        assert statut.has_submodules is True

    def test_sous_modules_en_quarantaine_ne_refusent_pas(self):
        probes = _probes(
            get_worktree_info=lambda wt, c: _info(has_submodules=True),
            lookup_pr_for_branch=lambda b, head_sha=None: _pr("MERGED"),
        )
        statut = _diagnostiquer(probes, quarantine_submodules=True)
        assert statut.decision == "REMOVE"

    def test_source_dirty_refusee(self):
        probes = _probes(
            get_worktree_info=lambda wt, c: _info(has_source_dirty=True),
            lookup_pr_for_branch=lambda b, head_sha=None: _pr("MERGED"),
        )
        statut = _diagnostiquer(probes)
        assert statut.decision == "REFUSE"
        assert statut.refusal_reason == "uncommitted_source_changes"
        assert statut.has_source_dirty is True

    def test_untracked_non_tolere_refuse_avec_son_compte(self):
        probes = _probes(
            get_worktree_info=lambda wt, c: _info(untracked=["a.py", "b.py", "c.txt"]),
            lookup_pr_for_branch=lambda b, head_sha=None: _pr("MERGED"),
        )
        statut = _diagnostiquer(probes)
        assert statut.decision == "REFUSE"
        assert statut.refusal_reason == "untolerated_untracked:3"
        # le refus est prononce AVANT la lecture des artefacts : il n'en
        # porte aucun -- pas meme les sous-modules.
        assert statut.has_submodules is False
        assert statut.ignored_extra == []
        assert statut.ignored_cache == []

    def test_untracked_tolere_ne_refuse_pas(self):
        probes = _probes(
            get_worktree_info=lambda wt, c: _info(untracked=[".cache/x"]),
            is_untracked_artifact=lambda chemin: True,
            lookup_pr_for_branch=lambda b, head_sha=None: _pr("MERGED"),
        )
        statut = _diagnostiquer(probes)
        assert statut.decision == "REMOVE"
        assert statut.untracked_paths == [".cache/x"]

    def test_enregistrement_mort_retire(self):
        probes = _probes(get_worktree_info=lambda wt, c: _info(dead_registration=True))
        statut = _diagnostiquer(probes)
        assert statut.decision == "REMOVE"
        assert statut.dead_registration is True

    def test_enregistrement_mort_prime_sur_la_salete(self):
        """Le predicat 1bis passe AVANT les predicats de salete (#14195)."""
        probes = _probes(
            get_worktree_info=lambda wt, c: _info(dead_registration=True,
                                                   has_source_dirty=True),
        )
        statut = _diagnostiquer(probes)
        assert statut.decision == "REMOVE"
        assert statut.refusal_reason is None


class TestContenuDejaPreserve:
    """Les predicats 5, 6 et 7, et la fenetre « agent vivant » (#18494)."""

    def test_contenu_sur_main_par_ascendance(self):
        probes = _probes(head_is_ancestor_of_main=lambda wt: True)
        statut = _diagnostiquer(probes)
        assert statut.decision == "REMOVE"
        assert statut.content_on_main is True
        assert statut.content_on_main_by == "ancestor"

    def test_fenetre_agent_vivant_refuse_le_contenu_sur_main(self):
        probes = _probes(
            head_is_ancestor_of_main=lambda wt: True,
            recent_activity_age_hours=lambda wt: 2.5,
        )
        statut = _diagnostiquer(probes)
        assert statut.decision == "REFUSE"
        assert statut.refusal_reason == "recent_activity:2.5h"
        assert statut.content_on_main is True

    def test_activite_vieille_le_contenu_sur_main_est_retirable(self):
        probes = _probes(
            head_is_ancestor_of_main=lambda wt: True,
            recent_activity_age_hours=lambda wt: 48.0,
        )
        statut = _diagnostiquer(probes)
        assert statut.decision == "REMOVE"

    def test_chemin_illisible_ne_protege_rien(self):
        """Age infini : aucune activite n'est prouvable (#18494)."""
        probes = _probes(
            head_is_ancestor_of_main=lambda wt: True,
            recent_activity_age_hours=lambda wt: float("inf"),
        )
        statut = _diagnostiquer(probes)
        assert statut.decision == "REMOVE"

    def test_age_negatif_borne_a_zero(self):
        """Un age negatif passe pour « recent » : il est borne a zero."""
        probes = _probes(
            head_is_ancestor_of_main=lambda wt: True,
            recent_activity_age_hours=lambda wt: -3.0,
        )
        statut = _diagnostiquer(probes, activity_window_h=0.0)
        assert statut.decision == "REMOVE"

    def test_jambe_patch_id(self):
        probes = _probes(content_delivered_by_patch_id=lambda wt: (1, 0))
        statut = _diagnostiquer(probes)
        assert statut.decision == "REMOVE"
        assert statut.content_on_main_by == "patch_id"

    def test_jambe_patch_id_elargie(self):
        probes = _probes(
            content_delivered_by_patch_id=lambda wt: (0, 1),
            content_delivered_by_branch_patch_id=lambda wt: (1, 0),
        )
        statut = _diagnostiquer(probes)
        assert statut.decision == "REMOVE"
        assert statut.content_on_main_by == "branch_patch_id"

    def test_patch_id_echoue_ne_franchit_pas(self):
        probes = _probes(
            content_delivered_by_patch_id=lambda wt: None,
            content_delivered_by_branch_patch_id=lambda wt: None,
        )
        statut = _diagnostiquer(probes)
        assert statut.decision == "REFUSE"
        assert statut.refusal_reason == "no_pr_match"

    def test_patch_id_avec_un_plus_ne_franchit_pas(self):
        probes = _probes(content_delivered_by_patch_id=lambda wt: (1, 1))
        statut = _diagnostiquer(probes)
        assert statut.decision == "REFUSE"
        assert statut.refusal_reason == "no_pr_match"

    def test_contenu_preserve_par_la_branche_distante(self):
        probes = _probes(
            content_preserved_on_origin_branch=lambda wt, b, t, r: True,
        )
        statut = _diagnostiquer(probes)
        assert statut.decision == "REMOVE"
        assert statut.content_preserved_by == "origin_branch"
        assert statut.content_on_main is False

    def test_branche_distante_indeterminee_refuse(self):
        probes = _probes(
            content_preserved_on_origin_branch=lambda wt, b, t, r: None,
        )
        statut = _diagnostiquer(probes)
        assert statut.decision == "REFUSE"
        assert statut.refusal_reason == "no_pr_match"


class TestHeadDetache:
    """Le refus historique et l'opt-in qui le leve (#14195, #17684)."""

    def test_detache_sur_main_refuse(self):
        probes = _probes(
            get_worktree_info=lambda wt, c: _info(branch=None),
            detached_head_is_on_main=lambda wt: True,
        )
        statut = _diagnostiquer(probes)
        assert statut.decision == "REFUSE"
        assert statut.refusal_reason == "detached_on_main"

    def test_detache_sans_correspondance_refuse(self):
        probes = _probes(get_worktree_info=lambda wt, c: _info(branch=None))
        statut = _diagnostiquer(probes)
        assert statut.decision == "REFUSE"
        assert statut.refusal_reason == "detached_no_match"

    def test_detache_optin_vieux_est_retire(self):
        probes = _probes(
            get_worktree_info=lambda wt, c: _info(branch=None),
            detached_head_is_on_main=lambda wt: True,
            recent_activity_age_hours=lambda wt: 24.0 * 30,
        )
        statut = _diagnostiquer(probes, include_detached_on_main=True,
                                min_detached_age_days=3.0)
        assert statut.decision == "REMOVE"
        assert statut.content_on_main is True
        assert statut.content_on_main_by == "detached_optin"
        assert statut.detached_min_age_days == 3.0

    def test_detache_optin_recent_refuse(self):
        probes = _probes(
            get_worktree_info=lambda wt, c: _info(branch=None),
            detached_head_is_on_main=lambda wt: True,
            recent_activity_age_hours=lambda wt: 1.0,
        )
        statut = _diagnostiquer(probes, include_detached_on_main=True,
                                min_detached_age_days=3.0)
        assert statut.decision == "REFUSE"
        assert statut.refusal_reason == "detached_on_main_young:1.0h"

    def test_le_garde_de_salete_prime_sur_l_optin(self):
        """Les gardes en amont ont deja refuse : l'opt-in n'arrive pas."""
        probes = _probes(
            get_worktree_info=lambda wt, c: _info(branch=None, has_source_dirty=True),
            detached_head_is_on_main=lambda wt: True,
            recent_activity_age_hours=lambda wt: 24.0 * 30,
        )
        statut = _diagnostiquer(probes, include_detached_on_main=True)
        assert statut.decision == "REFUSE"
        assert statut.refusal_reason == "uncommitted_source_changes"

    def test_le_garde_de_sous_modules_prime_sur_l_optin(self):
        """L'opt-in n'ouvre que le retrait, pas les autres gardes."""
        probes = _probes(
            get_worktree_info=lambda wt, c: _info(branch=None, has_submodules=True),
            detached_head_is_on_main=lambda wt: True,
            recent_activity_age_hours=lambda wt: 24.0 * 30,
        )
        statut = _diagnostiquer(probes, include_detached_on_main=True)
        assert statut.decision == "REFUSE"
        assert statut.refusal_reason == "contains_submodules"

    def test_l_optin_reverifie_la_salete(self):
        """Reverification defensive : un residu bloque l'opt-in aussi."""
        probes = _probes(
            get_worktree_info=lambda wt, c: _info(
                branch=None, untracked=["cache/x"], blocking_untracked=["cache/x"]),
            is_untracked_artifact=lambda chemin: True,
            detached_head_is_on_main=lambda wt: True,
            recent_activity_age_hours=lambda wt: 24.0 * 30,
        )
        statut = _diagnostiquer(probes, include_detached_on_main=True)
        assert statut.decision == "REFUSE"
        assert statut.refusal_reason == "detached_on_main_dirty"

    def test_l_optin_en_quarantaine_reverifie_les_sous_modules(self):
        probes = _probes(
            get_worktree_info=lambda wt, c: _info(branch=None, has_submodules=True),
            detached_head_is_on_main=lambda wt: True,
            recent_activity_age_hours=lambda wt: 24.0 * 30,
        )
        statut = _diagnostiquer(probes, include_detached_on_main=True,
                                quarantine_submodules=True)
        assert statut.decision == "REFUSE"
        assert statut.refusal_reason == "detached_on_main_dirty"


class TestGhIndisponible:
    """Le mode degrade (#21753) : aucun appel gh, et un refus nomme."""

    def test_gh_indisponible_refuse_sans_appeler_gh(self):
        probes = _probes(lookup_pr_for_branch=_interdit)
        statut = _diagnostiquer(probes, gh_unavailable_reason="gh: pas de jeton")
        assert statut.decision == "REFUSE"
        assert statut.refusal_reason == "no_gh_unverifiable"

    def test_gh_indisponible_sur_head_detache_refuse(self):
        probes = _probes(
            get_worktree_info=lambda wt, c: _info(branch=None),
            lookup_pr_for_detached_head=_interdit,
        )
        statut = _diagnostiquer(probes, gh_unavailable_reason="gh: pas de jeton")
        assert statut.decision == "REFUSE"
        assert statut.refusal_reason == "no_gh_unverifiable"

    def test_gh_indisponible_laisse_les_predicats_git_decider(self):
        probes = _probes(
            head_is_ancestor_of_main=lambda wt: True,
            lookup_pr_for_branch=_interdit,
        )
        statut = _diagnostiquer(probes, gh_unavailable_reason="gh: pas de jeton")
        assert statut.decision == "REMOVE"
        assert statut.content_on_main_by == "ancestor"

    def test_gh_indisponible_ne_suit_pas_la_branche_distante(self):
        probes = _probes(remote_head_for_head=_interdit)
        statut = _diagnostiquer(probes, gh_unavailable_reason="gh: pas de jeton")
        assert statut.refusal_reason == "no_gh_unverifiable"


class TestLecturesEtContrat:
    """Le contrat : entrees `None`, lectures inutiles, purete du module."""

    def test_les_entrees_none_sont_acceptees(self):
        probes = _probes(lookup_pr_for_branch=lambda b, head_sha=None: _pr("MERGED"))
        statut = _diagnostiquer(
            probes,
            head_sha=None,
            gh_unavailable_reason=None,
            max_pr_open_days=None,
            include_detached_on_main=False,
            min_detached_age_days=3.0,
        )
        assert statut.decision == "REMOVE"

    def test_une_lecture_inutile_n_est_pas_faite(self):
        """Le verdict tranche avant : aucune lecture de contenu n'a lieu."""
        probes = _probes(
            lookup_pr_for_branch=lambda b, head_sha=None: _pr("MERGED"),
            content_delivered_by_patch_id=_interdit,
            content_delivered_by_branch_patch_id=_interdit,
            local_head_sha=_interdit,
        )
        statut = _diagnostiquer(probes)
        assert statut.decision == "REMOVE"

    def test_une_lecture_de_gh_n_est_pas_faite_sans_branche(self):
        probes = _probes(
            get_worktree_info=lambda wt, c: _info(branch=None),
            lookup_pr_for_branch=_interdit,
        )
        statut = _diagnostiquer(probes)
        assert statut.decision == "REFUSE"
        assert statut.refusal_reason == "detached_no_match"

    def test_le_module_ne_parle_a_personne(self):
        """Ni git, ni disque, ni reseau : le module n'importe rien de cela."""
        source = Path(pd.__file__).read_text(encoding="utf-8")
        arbre = ast.parse(source)
        importes = set()
        for noeud in ast.walk(arbre):
            if isinstance(noeud, ast.Import):
                importes.update(ae.name.split(".")[0] for ae in noeud.names)
            elif isinstance(noeud, ast.ImportFrom) and noeud.module:
                importes.add(noeud.module.split(".")[0])
        assert importes <= {"__future__", "dataclasses", "typing"}, importes

    def test_le_statut_du_module_est_celui_de_l_organe(self):
        assert pmw.WorktreeStatus is pd.WorktreeStatus

    def test_l_organe_expose_diagnose_worktree(self):
        assert callable(pmw.diagnose_worktree)
        assert pmw.diagnose_worktree is not pd.diagnose_worktree

    def test_la_facade_de_l_organe_rend_le_meme_verdict(self, monkeypatch):
        """Le cablage : l'organe pose ses lectures, le module decide."""
        monkeypatch.setattr(
            pmw, "get_worktree_info",
            lambda wt, courant: _info(branch="feature/une-seule"))
        monkeypatch.setattr(
            pmw, "lookup_pr_for_branch",
            lambda branche, head_sha=None: _pr("MERGED"))
        statut = pmw.diagnose_worktree("C:/ferme/wt", "C:/ferme/courant")
        assert statut.decision == "REMOVE"
        assert statut.pr_state == "MERGED"
        assert isinstance(statut, pmw.WorktreeStatus)


class TestGardeWorktreeImbrique35287:
    """La garde des worktrees IMBRIQUES (#35287) : un verdict REMOVE dont
    le chemin contient un worktree enregistre devient REFUSE.

    Cas fondateur (28/12, passe de 03:17:02Z) : le parent
    `D:/dev/CoursIA/.tmp/34019-symbolicai` a ete RETIRE alors que son
    enfant `.tmp/35056-mgs-tsp` etait REFUSE (`pr_open:#35157`) dans la
    meme passe -- `git worktree remove` ne bloque pas sur un contenu
    ignore et a vide le dossier de l'enfant.
    """

    @staticmethod
    def _statut(path, decision="REMOVE", motif=None):
        return pd.WorktreeStatus(
            path=path, branch="feature/x", is_current=False,
            pr_state="MERGED" if decision == "REMOVE" else "OPEN",
            pr_number=1, pr_url=None, ahead_count=0,
            has_source_dirty=False, untracked_paths=[],
            decision=decision, refusal_reason=motif)

    def test_cas_fondateur_le_parent_devient_refuse(self):
        parent = self._statut("D:/dev/CoursIA/.tmp/34019-symbolicai")
        enfant = self._statut(
            "D:/dev/CoursIA/.tmp/34019-symbolicai/.tmp/35056-mgs-tsp",
            decision="REFUSE", motif="pr_open:#35157")
        rendus = pd.refuse_nested_worktree_parents([parent, enfant])
        assert rendus[0].decision == "REFUSE"
        assert rendus[0].refusal_reason == (
            "contains_nested_worktree:.tmp/35056-mgs-tsp")
        # L'enfant garde SON motif : il dit mieux pourquoi il est protege.
        assert (enfant.decision, enfant.refusal_reason) == (
            "REFUSE", "pr_open:#35157")

    def test_l_ordre_de_la_liste_ne_compte_pas(self):
        enfant = self._statut(
            "C:/ferme/p/.tmp/e", decision="REFUSE", motif="pr_open:#1")
        parent = self._statut("C:/ferme/p")
        pd.refuse_nested_worktree_parents([enfant, parent])
        assert parent.decision == "REFUSE"
        assert parent.refusal_reason == "contains_nested_worktree:.tmp/e"

    def test_un_prefixe_de_chaine_n_est_pas_une_imbrication(self):
        """`C:/ferme/wt` ne contient ni `C:/ferme/wt2` ni `C:/ferme/wt-bis` :
        la comparaison est par segments, pas par prefixe de chaine."""
        parent = self._statut("C:/ferme/wt")
        voisins = [self._statut("C:/ferme/wt2"),
                   self._statut("C:/ferme/wt-bis/.tmp/x")]
        pd.refuse_nested_worktree_parents([parent, *voisins])
        assert (parent.decision, parent.refusal_reason) == ("REMOVE", None)

    def test_separateurs_et_casse_ne_masquent_pas_l_imbrication(self):
        """`git worktree list --porcelain` ecrit des slash ; un appelant
        peut rendre la forme native. Sous Windows la casse ne distingue
        pas deux chemins qui designent le meme dossier."""
        parent = self._statut("D:/dev/CoursIA/.tmp/parent")
        enfant = self._statut("d:\\dev\\COURSIA\\.tmp\\parent\\.tmp\\enfant")
        pd.refuse_nested_worktree_parents([parent, enfant])
        assert parent.decision == "REFUSE"
        assert parent.refusal_reason == "contains_nested_worktree:.tmp/enfant"

    def test_chemins_egaux_et_segments_vides(self):
        for autre in ("C:/ferme/wt", "C:/ferme/wt/", "C:/ferme/./wt"):
            assert pd.nested_worktree_relative("C:/ferme/wt", autre) is None
        parent = self._statut("C:/ferme/wt")
        meme = self._statut("C:/ferme/wt/")
        pd.refuse_nested_worktree_parents([parent, meme])
        assert parent.decision == "REMOVE"

    def test_seuls_les_verdicts_remove_sont_touches(self):
        refuse = self._statut(
            "C:/ferme/p", decision="REFUSE", motif="no_pr_match")
        courant = self._statut(
            "C:/ferme/main", decision="SKIP_CURRENT",
            motif="current_worktree_not_removable")
        sans_enfant = self._statut("C:/ferme/p/.tmp/e")
        sous_le_courant = self._statut("C:/ferme/main/.tmp/e")
        rendus = pd.refuse_nested_worktree_parents(
            [refuse, courant, sans_enfant, sous_le_courant])
        assert len(rendus) == 4
        assert (refuse.decision, refuse.refusal_reason) == (
            "REFUSE", "no_pr_match")
        assert courant.decision == "SKIP_CURRENT"
        assert (sans_enfant.decision, sans_enfant.refusal_reason) == (
            "REMOVE", None)
        assert (sous_le_courant.decision, sous_le_courant.refusal_reason) == (
            "REMOVE", None)

    def test_plusieurs_enfants_le_plus_court_est_cite(self):
        parent = self._statut("C:/ferme/p")
        enfants = [
            self._statut("C:/ferme/p/.tmp/b/z"),
            self._statut("C:/ferme/p/.tmp/a", decision="REFUSE",
                         motif="no_pr_match"),
        ]
        pd.refuse_nested_worktree_parents([parent, *enfants])
        assert parent.refusal_reason == "contains_nested_worktree:.tmp/a"

    def test_sans_imbrication_rien_ne_bouge(self):
        statuts = [self._statut("C:/ferme/a"), self._statut("C:/ferme/b")]
        assert pd.refuse_nested_worktree_parents(statuts) is statuts
        assert [s.decision for s in statuts] == ["REMOVE", "REMOVE"]


if __name__ == "__main__":  # pragma: no cover
    import pytest

    sys.exit(pytest.main([__file__]))
