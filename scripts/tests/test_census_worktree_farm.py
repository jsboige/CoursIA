"""Temoins du census de ferme de worktrees (#28685).

Les deux correctifs de #28685 sont **fusionnes sans temoin** :

- #28697 -- le plafond `--pr-limit` ne fait plus lire « sans PR » une
  branche absente d'un index borne (le faux zero sur `recyclable`) ;
- #29720 -- le census lit les **tags** distants comme preservation, et
  distingue `retirable` / `bloque_par_git` / `contenu_a_preserver`.

Sans temoin, ces trois comportements peuvent revenir sans qu'aucun signal
ne le dise : le census est un organe de **decision** (liberer 111 Go), pas
un simple rapport. Ce fichier les epingle.

Chaque temoin porte sur la **fonction pure** quand c'est possible : le
verdict ne doit pas dependre d'une ferme reelle ni du reseau.
"""

from __future__ import annotations

import census_worktree_farm as census


# ---------------------------------------------------------------- #28697
# L'index borne : une branche absente n'est PAS « sans PR ».

def test_un_index_borne_dit_hors_index_et_pas_aucune_pr() -> None:
    assert census.pr_status_for(None, truncated=True) == "hors_index"


def test_un_index_complet_dit_aucune_pr() -> None:
    assert census.pr_status_for(None, truncated=False) == "aucune_pr"


def test_une_pr_dans_l_index_est_vue_meme_index_borne() -> None:
    assert census.pr_status_for({"state": "MERGED"}, truncated=True) == "vue"


# ---------------------------------------------------------------- #29720
# Le retrait : trois etats exclusifs, et la conservation par TAG.

_ETAT_PROPRE_PRESERVE = {"modified": 0, "untracked": 0, "preserved": True}


def test_un_worktree_propre_preserve_et_a_pr_fermee_est_recyclable() -> None:
    assert census.is_recyclable({"state": "MERGED"}, _ETAT_PROPRE_PRESERVE) is True
    assert census.is_recyclable({"state": "CLOSED"}, _ETAT_PROPRE_PRESERVE) is True


def test_une_pr_ouverte_nest_pas_recyclable() -> None:
    assert census.is_recyclable({"state": "OPEN"}, _ETAT_PROPRE_PRESERVE) is False


def test_un_arbre_sale_nest_pas_recyclable() -> None:
    sale = {"modified": 1, "untracked": 0, "preserved": True}
    assert census.is_recyclable({"state": "MERGED"}, sale) is False
    non_suivi = {"modified": 0, "untracked": 1, "preserved": True}
    assert census.is_recyclable({"state": "MERGED"}, non_suivi) is False


def test_un_etat_de_conservation_illisible_nest_pas_une_preservation() -> None:
    inconnu = {"modified": 0, "untracked": 0, "preserved": None}
    assert census.is_recyclable({"state": "MERGED"}, inconnu) is False


def test_le_verdict_de_retrait_distingue_les_trois_etats() -> None:
    assert census.verdict_retrait({"state": "MERGED"}, _ETAT_PROPRE_PRESERVE, False) == census.RETIRABLE
    assert census.verdict_retrait({"state": "MERGED"}, _ETAT_PROPRE_PRESERVE, True) == census.BLOQUE_PAR_GIT
    sale = {"modified": 2, "untracked": 0, "preserved": True}
    assert census.verdict_retrait({"state": "MERGED"}, sale, True) == census.CONTENU_A_PRESERVER


def test_le_verdict_de_retrait_est_absent_si_la_pr_nest_pas_fermee() -> None:
    assert census.verdict_retrait({"state": "OPEN"}, _ETAT_PROPRE_PRESERVE, False) is None
    assert census.verdict_retrait(None, _ETAT_PROPRE_PRESERVE, False) is None


# ---------------------------------------------------------------- #29720
# La conservation se lit sur TOUTES les refs distantes, tags compris.

def test_un_tag_distant_preserve_le_head(monkeypatch) -> None:
    """Un tag `preserve/stale-*` vaut preservation, comme une branche."""

    def _git_faux(path: str, *args: str) -> tuple[int, str]:
        if args[:2] == ("status", "--porcelain"):
            return 0, ""
        if args[:2] == ("rev-parse", "HEAD"):
            return 0, "deadbeef"
        return 1, ""

    monkeypatch.setattr(census, "git", _git_faux)
    # Le jeu de refs contient le HEAD par l'intermediaire d'un TAG.
    etat = census.worktree_state("/faux", "br", remote_refs={"deadbeef"})
    assert etat["preserved"] is True


def test_un_head_absent_des_refs_distantes_nest_pas_preserve(monkeypatch) -> None:
    def _git_faux(path: str, *args: str) -> tuple[int, str]:
        if args[:2] == ("status", "--porcelain"):
            return 0, ""
        if args[:2] == ("rev-parse", "HEAD"):
            return 0, "deadbeef"
        return 1, ""

    monkeypatch.setattr(census, "git", _git_faux)
    etat = census.worktree_state("/faux", "br", remote_refs={"autre-sha"})
    assert etat["preserved"] is False


def test_un_distant_injoignable_ne_preserve_rien(monkeypatch) -> None:
    def _git_faux(path: str, *args: str) -> tuple[int, str]:
        return 1, ""

    monkeypatch.setattr(census, "git", _git_faux)
    etat = census.worktree_state("/faux", "br", remote_refs=None)
    assert etat["preserved"] is None
    assert census.is_recyclable({"state": "MERGED"}, etat) is False


def test_le_jeu_de_refs_distantes_comprend_branches_et_tags(monkeypatch) -> None:
    """`git ls-remote --refs origin` rend branches ET tags : les deux comptent."""

    class _Reponse:
        returncode = 0
        stdout = (
            "sha1\trefs/heads/feature/x\n"
            "sha2\trefs/tags/preserve/stale-20261126T0245Z/23073-pythonnet\n"
        )
        stderr = ""

    monkeypatch.setattr(census.subprocess, "run", lambda *a, **k: _Reponse())
    refs = census.fetch_remote_refs("/faux")
    assert refs == {"sha1", "sha2"}


# ---------------------------------------------------------------- attribution
def test_l_attribution_lit_la_premiere_ligne_non_vide_seule() -> None:
    body = "Grain: DEEP/guard — lane myia-ai-01:CoursIA-2 — prev: MED/guard #1\n\n"
    assert census.lane_from_body(body) == "myia-ai-01:CoursIA-2"


def test_une_lane_mentionnee_plus_bas_ne_detourne_pas_l_attribution() -> None:
    body = "Titre sans tag\n\nmerci a myia-po-2024:CoursIA-3 pour la relecture\n"
    assert census.lane_from_body(body) is None
