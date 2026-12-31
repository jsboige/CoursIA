"""La preuve de livraison par le DIFF (revue 5967171401, 19/11).

Un marqueur `[DELIVERED]` **designe** une PR a verifier ; la preuve, c'est le
diff de cette PR couvrant le perimetre declare. Meme marqueur, deux diffs,
deux verdicts : c'est le temoin demande par la revue.

**Revision du 19/11 (revue du coordinateur, DM `night-27242-glob-is-not-whole-scope`)** :
le perimetre d'une tranche livree est ecrit en **chemins explicites** (la
pratique des tranches livrees sur #27242), et un **glob ne certifie jamais la
completude** : une seule modification sous `scripts/tests/**` ne prouve pas
que le perimetre est couvert. Deux controles negatifs verrouillent la regle.

**Revision du 19/11, 2e tour (DM `night-27242-unknown-scope-stays-in-rotation`)** :
une livraison complete exige **deux** choses -- un perimetre **independant
du marqueur de livraison** (l'attribution portee par l'issue) et **l'etat de
la PR**. Deux temoins le verrouillent : l'issue **sans attribution** et la PR
**fermee sans fusion** ne livrent pas l'issue ; elle reste dans la rotation.
"""
from __future__ import annotations

import sys
from datetime import UTC, datetime
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from coordination import tapis_diff as td
from coordination import tapis_lisibles as tl
from coordination import tapis_perimetre as tp
from coordination import tapis_qualification as tq
from coordination.tapis_marqueurs import evenements
from coordination.tapis_preuve import Preuve

NOW = datetime(2026, 11, 18, 9, 0, tzinfo=UTC)
LANE = "myia-ai-01:CoursIA-2"

MARQUEUR = ("[DELIVERED] lane myia-ai-01:CoursIA-2 -- PR #27242 -- "
            "paths: scripts/coordination/tapis_diff.py, scripts/tests/test_tapis_diff.py")
MARQUEUR_GLOBE = ("[DELIVERED] lane myia-ai-01:CoursIA-2 -- PR #27242 -- "
                   "paths: scripts/coordination/tapis_diff.py, scripts/tests/**")
COMPLET = ["scripts/coordination/tapis_diff.py", "scripts/tests/test_tapis_diff.py"]
PARTIEL = ["scripts/coordination/tapis_diff.py"]

#: L'issue porte une attribution (deux fichiers) ; la tranche livree n'en
#: declare qu'un : la livraison est complete sur SON perimetre, mais plus
#: etroite que l'issue.
ATTRIBUTION = ("[CLAIMED] lane myia-ai-01:CoursIA-2 -- paths: "
               "scripts/coordination/tapis_diff.py, scripts/tests/test_tapis_qualification.py")
TRANCHE_ETROITE = ("[DELIVERED] lane myia-ai-01:CoursIA-2 -- PR #27242 -- "
                    "paths: scripts/coordination/tapis_diff.py")

#: L'attribution **egale** au perimetre livre : une livraison complete, sur
#: une issue dont le perimetre attribue est connu et couvert.
ATTRIBUTION_EGALE = ("[CLAIMED] lane myia-ai-01:CoursIA-2 -- paths: "
                     "scripts/coordination/tapis_diff.py, scripts/tests/test_tapis_diff.py")
PERIMETRE_ATTRIBUE = ["scripts/coordination/tapis_diff.py",
                      "scripts/tests/test_tapis_diff.py"]


def _preuve(fichiers, etat: str = "OPEN", fusionne: bool = False) -> Preuve:
    """La preuve d'une livraison : les fichiers modifies ET l'etat de la PR."""
    return Preuve(tuple(fichiers), etat, fusionne)


def _issue(body: str = MARQUEUR, autres: list[str] | None = None) -> dict:
    commentaires = [{"created_at": "2026-11-10T00:00:00Z",
                     "author": "jsboige", "body": body}]
    for i, autre in enumerate(autres or []):
        commentaires.append({"created_at": f"2026-11-1{i}T00:00:00Z",
                             "author": "jsboige", "body": autre})
    return {"number": 7, "title": "Grain 7", "body": "",
            "created_at": "2026-11-01T00:00:00Z",
            "comments": commentaires,
            "comments_total": len(commentaires), "labels": []}


def _faux_lecture(monkeypatch, issue: dict):
    """La lecture ciblee rend l'issue ; le fil complet rend son commentaire."""
    monkeypatch.setattr(tq.tapis_lot.gh_selection, "qualifier",
                        lambda run, depot, numeros=None: {7: issue})
    monkeypatch.setattr(tq.tapis_fenetre, "fil_complet",
                        lambda numero: issue["comments"])


def _run() -> str:
    return "[]"


def test_le_meme_marqueur_deux_diffs_deux_verdicts():
    """LE temoin demande : meme marqueur, deux diffs, verdict different."""
    complet = td.verdict(MARQUEUR, _preuve(COMPLET), PERIMETRE_ATTRIBUE)
    partiel = td.verdict(MARQUEUR, _preuve(PARTIEL), PERIMETRE_ATTRIBUE)
    assert complet[0] == td.COUVRE, complet[1]
    assert partiel[0] == td.TRANCHE, partiel[1]
    assert "scripts/tests/test_tapis_diff.py" in partiel[1], "le manque est dit"


def test_un_seul_fichier_sous_un_glob_qui_en_attend_plusieurs_ne_couvre_pas():
    """NEGATIF 1 (demande par la revue du 19/11).

    Un glob ne dit pas combien de fichiers il attend : une seule
    modification sous `scripts/tests/**` ne prouve pas que le perimetre est
    couvert. Le verdict est `tranche`, jamais `couvre`.
    """
    code, detail = td.verdict(MARQUEUR_GLOBE, _preuve(COMPLET), PERIMETRE_ATTRIBUE)
    assert code == td.TRANCHE, detail
    assert "scripts/tests/**" in detail, "le glob est dit"
    assert "ne certifie pas la completude" in detail


def test_une_livraison_complete_plus_etroite_que_l_issue_ne_couvre_pas():
    """NEGATIF 2 (demande par la revue du 19/11).

    La tranche livree est complete sur SON perimetre (le diff contient le
    fichier declare), mais l'issue porte une attribution plus large : la
    livraison ne livre pas l'issue, elle reste dans la rotation.
    """
    code, detail = td.verdict(TRANCHE_ETROITE, _preuve(["scripts/coordination/tapis_diff.py"]),
                               ["scripts/coordination/tapis_diff.py",
                                "scripts/tests/test_tapis_qualification.py"])
    assert code == td.TRANCHE, detail
    assert "plus etroit que l'issue" in detail
    assert "scripts/tests/test_tapis_qualification.py" in detail, "le manque est dit"


def test_une_issue_sans_attribution_ne_livrait_pas_l_issue():
    """TEMOIN 3 (demande du coordinateur, 19/11).

    L'issue ne porte **aucun** marqueur d'attribution : son perimetre
    attribue est **inconnu**, pas « vide et donc satisfait ». Le diff peut
    attester une **tranche**, pas une livraison complete : l'issue reste
    dans la rotation.
    """
    code, detail = td.verdict(MARQUEUR, _preuve(COMPLET))
    assert code == td.TRANCHE, detail
    assert "attribution inconnue" in detail, detail
    assert "tranche" in detail


def test_une_attribution_globale_ne_livrait_pas_l_issue():
    """L'attribution **globale** (marqueur sans `paths:`) ne certifie rien.

    Son perimetre est l'issue entiere : un diff ne peut pas le couvrir, il
    n'atteste qu'une tranche.
    """
    code, detail = td.verdict(MARQUEUR, _preuve(COMPLET), [])
    assert code == td.TRANCHE, detail
    assert "attribution globale" in detail


def test_une_pr_fermee_sans_fusion_ne_livrait_pas_l_issue():
    """TEMOIN 4 (demande du coordinateur, 19/11).

    `/files` ne dit pas si la PR a ete integree : une PR **fermee sans
    fusion** porte un diff complet, mais le travail n'est jamais arrive sur
    `main`. La livraison n'a pas eu lieu.
    """
    code, detail = td.verdict(MARQUEUR, _preuve(COMPLET, "CLOSED", False),
                               PERIMETRE_ATTRIBUE)
    assert code == td.A_VERIFIER, detail
    assert "fermee sans fusion" in detail


def test_une_pr_fusionnee_livrait_bien_l_issue():
    """Le temoin positif de l'etat : une PR fusionnee atteste la livraison."""
    code, detail = td.verdict(MARQUEUR, _preuve(COMPLET, "CLOSED", True),
                               PERIMETRE_ATTRIBUE)
    assert code == td.COUVRE, detail


def test_un_etat_de_pr_inconnu_ne_prouve_rien():
    """Une preuve sans etat est **incomplete** : fail-CLOSED, elle n'atteste
    pas une livraison complete."""
    code, detail = td.verdict(MARQUEUR, Preuve(tuple(COMPLET)), PERIMETRE_ATTRIBUE)
    assert code == td.A_VERIFIER, detail
    assert "etat de la PR inconnu" in detail


def test_une_issue_sans_attribution_reste_dans_la_rotation(monkeypatch):
    """Le temoin 3 vu par la qualification : l'issue reste servable."""
    _faux_lecture(monkeypatch, _issue())
    servis, ecartees, echecs, arrete, appels, chrono = tq.qualifier(
        [7], LANE, NOW, 45, [], _run, preuve=lambda pr: _preuve(COMPLET))
    assert [e.numero for e in servis] == [7], "l'issue reste dans la rotation"
    assert 7 not in ecartees


def test_une_pr_fermee_sans_fusion_reste_dans_la_rotation(monkeypatch):
    """Le temoin 4 vu par la qualification : l'issue reste servable."""
    _faux_lecture(monkeypatch, _issue(MARQUEUR, autres=[ATTRIBUTION_EGALE]))
    servis, ecartees, echecs, arrete, appels, chrono = tq.qualifier(
        [7], LANE, NOW, 45, [], _run,
        preuve=lambda pr: _preuve(COMPLET, "CLOSED", False))
    assert [e.numero for e in servis] == [7], "l'issue reste dans la rotation"
    assert 7 not in ecartees
    assert any("fermee sans fusion" in n for n in servis[0].notes)


def test_une_attribution_plus_large_que_la_tranche_laisse_l_issue_servie(monkeypatch):
    """Le meme cas, vu par la qualification : l'issue reste dans la file."""
    _faux_lecture(monkeypatch, _issue(TRANCHE_ETROITE, autres=[ATTRIBUTION]))
    servis, ecartees, echecs, arrete, appels, chrono = tq.qualifier(
        [7], LANE, NOW, 45, [], _run,
        preuve=lambda pr: _preuve(["scripts/coordination/tapis_diff.py"]))
    assert [e.numero for e in servis] == [7], "l'issue reste dans la rotation"
    assert 7 not in ecartees


def test_un_diff_absent_ne_prouve_rien():
    """Pas de diff, pas de preuve : l'issue reste dans la rotation."""
    assert td.verdict(MARQUEUR, None)[0] == td.A_VERIFIER


def test_un_marqueur_sans_perimetre_ne_prouve_rien():
    ligne = "[DELIVERED] lane myia-ai-01:CoursIA-2 -- PR #27242"
    assert td.verdict(ligne, _preuve(COMPLET))[0] == td.A_VERIFIER


def test_un_marqueur_sans_pr_designee_ne_prouve_rien():
    ligne = "[DELIVERED] lane myia-ai-01:CoursIA-2 -- paths: a/**"
    assert td.verdict(ligne, _preuve(["a/x.py"]))[0] == td.A_VERIFIER


def test_un_diff_complet_prouve_la_livraison(monkeypatch):
    """Le diff couvre le perimetre, l'attribution est connue et couverte, la
    PR est integree : l'issue est livree, elle sort de la file."""
    _faux_lecture(monkeypatch, _issue(MARQUEUR, autres=[ATTRIBUTION_EGALE]))
    servis, ecartees, echecs, arrete, appels, chrono = tq.qualifier(
        [7], LANE, NOW, 45, [], _run, preuve=lambda pr: _preuve(COMPLET))
    assert [e.numero for e in servis] == [], "une livraison prouvee n'est pas servie"
    assert ecartees[7]["code"] == "LIVREE"
    assert "couvre" in ecartees[7]["motif"]


def test_un_diff_partiel_laisse_l_issue_dans_la_rotation(monkeypatch):
    """Le diff ne couvre qu'une tranche : l'issue reste dans la rotation."""
    _faux_lecture(monkeypatch, _issue())
    servis, ecartees, echecs, arrete, appels, chrono = tq.qualifier(
        [7], LANE, NOW, 45, [], _run, preuve=lambda pr: _preuve(PARTIEL))
    assert [e.numero for e in servis] == [7], "l'issue revient dans la file"
    assert 7 not in ecartees
    assert any("reste dans la rotation" in n for n in servis[0].notes)


def test_sans_preuve_le_classement_reste_sur_le_marqueur(monkeypatch):
    """Pas de `preuve` : rien ne change (le classement n'est pas bascule)."""
    _faux_lecture(monkeypatch, _issue())
    servis, ecartees, echecs, arrete, appels, chrono = tq.qualifier(
        [7], LANE, NOW, 45, [], _run)
    assert [e.numero for e in servis] == [7]


def test_un_marqueur_sans_paths_ne_livrait_plus_l_issue(monkeypatch):
    """Un marqueur sans perimetre ne prouve rien : l'issue reste servable."""
    ligne = "[DELIVERED] lane myia-ai-01:CoursIA-2 -- PR #27242"
    _faux_lecture(monkeypatch, _issue(ligne))
    servis, ecartees, echecs, arrete, appels, chrono = tq.qualifier(
        [7], LANE, NOW, 45, [], _run, preuve=lambda pr: _preuve(COMPLET))
    assert [e.numero for e in servis] == [7], "l'issue reste dans la rotation"
    assert 7 not in ecartees


# ======================================================================
# Tranche 2 de #24461 -- quelles livraisons la preuve a le droit de lire.
# ======================================================================

#: Une relecture de critere : un `[DELIVERED]` **sans PR designee** (forme
#: mesuree sur #24995 le 22/11). Aucun diff ne peut le verifier.
SANS_PR = ("[DELIVERED] lane myia-po-2024:CoursIA -- relecture du critere 4 "
           "rendue -- paths: docs/curriculum/taxonomy/search.json")

#: Une retractation : elle desarme les livraisons qui la precedent.
REVOCATION = ("[NOT-DELIVERED] lane myia-ai-01:CoursIA-2 -- la preuve ne tient "
              "plus : la PR a ete fermee sans fusion")

#: Un claim de dispatch : aucune clause de perimetre, donc l'issue entiere,
#: meme mele aux claims bornes d'autres lanes (#24012, #25644).
CLAIM_GLOBAL = ("[CLAIMED] lane myia-po-2024:CoursIA -- prise en charge au "
                "dispatch, perimetre a preciser")


class _Etat:
    """L'ecart d'une issue, tel que `decider` le lit et le reecrit."""

    def __init__(self, numero: int = 7, ecart: str | None = "LIVREE"):
        self.numero, self.ecart, self.motif, self.notes = numero, ecart, "", []


def _decider(commentaires: list[dict], code: str | None = "LIVREE", preuve=None):
    e = _Etat(ecart=code)
    rendu = td.decider(e, commentaires, code, preuve or (lambda pr: _preuve(COMPLET)))
    return e, rendu


def test_une_relecture_de_critere_sans_pr_ne_leve_pas_la_preuve_qui_la_precede():
    """#24461 tranche 2, cas #24995 : la relecture de critere du 22/11 ne
    designe aucune PR. La livraison verifiable qui la precede reste la preuve
    -- l'issue est livree, elle ne revient pas dans la rotation."""
    comments = _issue(MARQUEUR, autres=[ATTRIBUTION_EGALE, SANS_PR])["comments"]
    e, rendu = _decider(comments)
    assert rendu == "LIVREE", e.notes
    assert "couvre" in e.motif
    assert e.ecart == "LIVREE"


def test_un_marqueur_sans_pr_seul_ne_prouve_rien_et_le_dit():
    """Sans livraison verifiable, rien n'est prouve -- et la note dit
    pourquoi : ni PR designee, ni perimetre, ou retractation."""
    e, rendu = _decider(_issue(SANS_PR)["comments"])
    assert rendu is None
    assert e.ecart is None
    assert any("aucune livraison verifiable" in n for n in e.notes), e.notes


def test_une_revocation_desarme_la_livraison_qui_la_precede():
    """Un `[NOT-DELIVERED]` posterieur defait la livraison d'avant : sans
    cette borne, la voie unique lirait une preuve que le fil a retiree."""
    comments = _issue(MARQUEUR, autres=[ATTRIBUTION_EGALE, REVOCATION])["comments"]
    e, rendu = _decider(comments)
    assert rendu is None, e.notes
    assert e.ecart is None
    assert any("aucune livraison verifiable" in n for n in e.notes), e.notes


def test_un_claim_sans_perimetre_mele_rend_l_attribution_globale():
    """#24461 tranche 2, cas #24012/#25644 : un claim sans clause attribue
    l'issue entiere (`check_lane_claim` le lit epic-wide) ; mele aux claims
    bornes, il ne disparait pas de l'union."""
    evts = evenements([
        {"created_at": "2026-11-10T00:00:00Z", "body": ATTRIBUTION_EGALE},
        {"created_at": "2026-11-11T00:00:00Z", "body": CLAIM_GLOBAL},
    ])
    assert tp.attribution(evts) == []
    assert tl.lanes_sans_perimetre(evts) == ["myia-po-2024:CoursIA"]


def test_l_attribution_globale_nomme_la_lane_a_amender():
    """La note ne se contente pas de « global » : elle nomme la lane dont le
    claim n'a pas de perimetre, et l'acte qui le repare."""
    comments = _issue(MARQUEUR,
                      autres=[ATTRIBUTION_EGALE, CLAIM_GLOBAL])["comments"]
    e, rendu = _decider(comments)
    assert rendu is None, e.notes
    assert 7 not in (e.ecart,), "l'issue reste dans la rotation"
    note = next(n for n in e.notes if "attribution globale" in n)
    assert "myia-po-2024:CoursIA" in note, note
    assert "amender" in note, note


# ======================================================================
# #30839 -- un claim RENDU sans livraison n'attribue plus rien a l'issue.
# ======================================================================

#: La forme mesuree sur #30839 : une autre lane claime avec un glob, puis rend
#: la main sans avoir rien ecrit.
CLAIM_AUTRE = ("[CLAIMED] lane myia-po-2025:CoursIA -- paths: "
               "scripts/coordination/tapis_diff.py, scripts/coordination/ict-46-*.yaml")
RENDU_AUTRE = "[RELEASED] lane myia-po-2025:CoursIA -- aucun fichier ecrit"
RENDU_LIVREUSE = "[RELEASED] lane myia-ai-01:CoursIA-2 -- PR #27242 fusionnee"


def test_un_claim_rendu_sans_livraison_ne_retient_plus_l_issue():
    comments = _issue(CLAIM_AUTRE, autres=[
        RENDU_AUTRE, ATTRIBUTION_EGALE, MARQUEUR])["comments"]
    assert tp.attribution(evenements(comments)) == PERIMETRE_ATTRIBUE
    e, rendu = _decider(comments)
    assert rendu == "LIVREE", e.notes


def test_un_claim_qui_n_est_pas_rendu_reste_ouvert():
    """Controle negatif : sans `[RELEASED]`, le perimetre de l'autre lane
    reste attribue et la livraison ne le couvre pas."""
    comments = _issue(CLAIM_AUTRE,
                      autres=[ATTRIBUTION_EGALE, MARQUEUR])["comments"]
    assert "scripts/coordination/ict-46-*.yaml" in tp.attribution(
        evenements(comments))
    e, rendu = _decider(comments)
    assert rendu is None, e.notes


def test_le_retrait_qui_suit_une_livraison_garde_le_perimetre_livre():
    """Rendre la main apres avoir livre n'efface pas ce que le diff couvre :
    sinon l'issue livree reviendrait en rotation, attribution inconnue."""
    comments = _issue(ATTRIBUTION_EGALE,
                      autres=[MARQUEUR, RENDU_LIVREUSE])["comments"]
    assert tp.attribution(evenements(comments)) == PERIMETRE_ATTRIBUE
    e, rendu = _decider(comments)
    assert rendu == "LIVREE", e.notes


def test_un_nouveau_claim_apres_un_retrait_rouvre_le_perimetre():
    comments = _issue(CLAIM_AUTRE,
                      autres=[RENDU_AUTRE, CLAIM_AUTRE])["comments"]
    assert tp.attribution(evenements(comments)) == [
        "scripts/coordination/tapis_diff.py",
        "scripts/coordination/ict-46-*.yaml"]


# ======================================================================
# #32138 -- un reste nomme par le MARQUEUR DE LIVRAISON ne livre pas
# l'issue : l'ecart LIVREE degrade en tranche, l'issue reste en rotation.
# ======================================================================

#: Le marqueur mesure sur #32029 (livraison de myia-po-2025) : la correction
#: est **partielle** et la formulation C# **reste** signalee dans le fil.
MARQUEUR_AVEC_RESTE = (
    "[DELIVERED] lane myia-po-2025:CoursIA -- PR #32042 -- paths: "
    "scripts/coordination/tapis_diff.py, scripts/tests/test_tapis_diff.py -- "
    "correction Python partielle ; formulation C# reste signalee dans le fil.")

#: La negation : la livraison est complete, et le marqueur le dit. La phrase
#: niee porte un mot de CONTEXTE (« sur cette tranche ») : sans lui, la
#: conjonction de la famille ne lirait rien et le controle negatif serait
#: inerte -- le test passerait meme si NEGATION etait neutralisee (revue).
MARQUEUR_NEGATION = (
    "[DELIVERED] lane myia-po-2025:CoursIA -- PR #32042 -- paths: "
    "scripts/coordination/tapis_diff.py, scripts/tests/test_tapis_diff.py -- "
    "livraison complete de la tranche ; il ne reste rien a faire sur cette tranche.")

#: La formule de fin de tranche : « pas de tranche suivante » nie le reste.
MARQUEUR_TRANCHES_FERMES = (
    "[DELIVERED] lane myia-po-2025:CoursIA -- PR #32042 -- paths: "
    "scripts/coordination/tapis_diff.py, scripts/tests/test_tapis_diff.py -- "
    "livraison complete de la tranche ; pas de tranche suivante.")


def test_un_marqueur_qui_nomme_un_reste_ne_livrait_pas_l_issue():
    """TEMOIN (#32138) : le marqueur de livraison LUI-MEME nomme un reste.

    Le diff couvre le perimetre declare, mais la livraison est une **tranche**
    (« correction Python partielle ; formulation C# reste signalee dans le
    fil ») : l'ecart `LIVREE` degrade, l'issue reste dans la rotation.
    """
    comments = _issue(MARQUEUR_AVEC_RESTE, autres=[ATTRIBUTION_EGALE])["comments"]
    e, rendu = _decider(comments)
    assert rendu is None, e.notes
    assert e.ecart is None, "l'ecart LIVREE est retire"
    note = " ".join(e.notes)
    assert "reste" in note, note
    assert "formulation C# reste signalee dans le fil" in note, note
    assert "l'issue reste dans la rotation" in note, note


def test_une_livraison_complete_qui_nie_le_reste_livrait_l_issue():
    """NEGATIF (#32138) : le garde-fou de negation.

    « il ne reste rien a faire sur cette tranche » ne degrade pas une
    livraison complete : le mot « reste » y est, mais il est nie. Le mot de
    CONTEXTE est porte par la phrase niee : le detecteur de la famille la
    lit donc, et c'est la negation -- et non un vide de detection -- qui
    decide.
    """
    comments = _issue(MARQUEUR_NEGATION, autres=[ATTRIBUTION_EGALE])["comments"]
    e, rendu = _decider(comments)
    assert rendu == "LIVREE", e.notes
    assert e.ecart == "LIVREE"
    assert "couvre" in e.motif


def test_le_controle_negatif_de_negation_rend_rouge_quand_la_negation_est_morte(
        monkeypatch):
    """Le controle negatif teste REELLEMENT le garde-fou (#32138).

    Avec une negation qui ne matche jamais, la meme livraison complete qui
    nie le reste doit redevenir une **tranche** : la note nomme la phrase
    niee. Sans ce témoin, un controle negatif qui ne porterait pas le mot de
    CONTEXTE ne testerait rien -- c'est l'inertie mesuree par la revue.
    """
    from coordination import tapis_livree as tv

    class NegationMorte:
        @staticmethod
        def search(texte):
            return None

    monkeypatch.setattr(tv, "NEGATION", NegationMorte())
    comments = _issue(MARQUEUR_NEGATION, autres=[ATTRIBUTION_EGALE])["comments"]
    e, rendu = _decider(comments)
    assert rendu is None, e.notes
    assert e.ecart is None
    note = " ".join(e.notes)
    assert "il ne reste rien a faire sur cette tranche" in note, note
    assert "l'issue reste dans la rotation" in note, note


def test_une_phrase_mixte_ne_laisse_pas_la_negation_voisine_nier_le_reste():
    """La negation s'arrete a la proposition qui porte le reste (#32138).

    Le reste est nomme dans une proposition, nie dans la suivante : les deux
    propositions portent REQUI, et la negation de l'une ne neutralise pas
    l'autre. Le reste de la premiere proposition reste la preuve.
    """
    from coordination import tapis_livree as tv

    mixte = ("[DELIVERED] lane myia-po-2025:CoursIA -- PR #32042 -- paths: "
             "scripts/coordination/tapis_diff.py -- la formulation C# reste "
             "signalee dans le fil, mais il ne reste rien a faire sur cette tranche.")
    attendu = ("[DELIVERED] lane myia-po-2025:CoursIA -- PR #32042 -- paths: "
               "scripts/coordination/tapis_diff.py -- la formulation C# reste "
               "signalee dans le fil, mais il ne reste rien a faire sur cette tranche.")
    assert tv.reste_annonce(mixte) == attendu
    assert tv.reste_annonce(MARQUEUR_NEGATION) is None


def test_une_livraison_qui_dit_pas_de_tranche_suivante_livrait_l_issue():
    """NEGATIF 2 (#32138) : « pas de tranche suivante » nie le reste.

    La formule est frequente dans un marqueur de fin de tranche : le mot
    « tranche suivante » y est, mais il est nie. Le garde-fou de negation
    l'ecarte, la livraison reste une livraison.
    """
    comments = _issue(MARQUEUR_TRANCHES_FERMES, autres=[ATTRIBUTION_EGALE])["comments"]
    e, rendu = _decider(comments)
    assert rendu == "LIVREE", e.notes
    assert e.ecart == "LIVREE"


def test_le_reste_est_detecte_par_le_detecteur_de_la_famille():
    """Le detecteur du reste est celui de la famille, APPele (#32138).

    `tapis_livree.reste_annonce` rend la meme phrase que
    `requalify_merged_exclusions.preuve_reste` : la famille n'est ni reecrite
    ni dupliquee, seul le garde-fou de negation est local.
    """
    from coordination import requalify_merged_exclusions as rme
    from coordination import tapis_livree as tv

    attendu = rme.preuve_reste(MARQUEUR_AVEC_RESTE)
    assert attendu, "la famille voit le reste"
    assert tv.reste_annonce(MARQUEUR_AVEC_RESTE) == attendu
    assert tv.reste_annonce(MARQUEUR_NEGATION) is None
    assert tv.reste_annonce(MARQUEUR_TRANCHES_FERMES) is None


def test_un_marqueur_qui_nomme_un_reste_laisse_l_issue_dans_la_rotation(monkeypatch):
    """Le meme cas, vu par la qualification : l'issue reste servable."""
    _faux_lecture(monkeypatch,
                   _issue(MARQUEUR_AVEC_RESTE, autres=[ATTRIBUTION_EGALE]))
    servis, ecartees, echecs, arrete, appels, chrono = tq.qualifier(
        [7], LANE, NOW, 45, [], _run, preuve=lambda pr: _preuve(COMPLET))
    assert [e.numero for e in servis] == [7], "l'issue reste dans la rotation"
    assert 7 not in ecartees
    assert any("reste" in n for n in servis[0].notes), servis[0].notes
    assert any("formulation C# reste signalee dans le fil" in n
               for n in servis[0].notes), servis[0].notes


def test_main_affiche_le_reste_annonce_a_cote_du_verdict(capsys):
    """La CLI lit le meme reste que `decider` : tranche, et phrase dite."""
    argv = ["--marqueur", MARQUEUR_AVEC_RESTE,
            "--diff", ",".join(COMPLET),
            "--attribution", ",".join(PERIMETRE_ATTRIBUE), "--etat", "OPEN"]
    assert td.main(argv) == 1
    sortie = capsys.readouterr().out
    assert "tranche" in sortie
    assert "formulation C# reste signalee dans le fil" in sortie


def test_main_laisse_une_negation_livrer(capsys):
    """A l'inverse, la negation ne rend pas la CLI plus severe que `decider`."""
    argv = ["--marqueur", MARQUEUR_NEGATION,
            "--diff", ",".join(COMPLET),
            "--attribution", ",".join(PERIMETRE_ATTRIBUE), "--etat", "OPEN"]
    assert td.main(argv) == 0
    assert "couvre" in capsys.readouterr().out


# ======================================================================
# Le cumul des livraisons (#26364) : une issue livree en plusieurs tranches.
# ======================================================================

ATTRIBUTION_CUMUL = ("[CLAIMED] lane myia-ai-01:CoursIA-2 -- paths: "
                     "scripts/coordination/tapis_diff.py, scripts/tests/test_tapis_diff.py")
TRANCHE_MOTEUR = ("[DELIVERED] lane myia-ai-01:CoursIA-2 -- PR #27242 -- "
                  "paths: scripts/coordination/tapis_diff.py")
TRANCHE_TEST = ("[DELIVERED] lane myia-ai-01:CoursIA-2 -- PR #27243 -- "
                "paths: scripts/tests/test_tapis_diff.py")
TRANCHE_AVEC_RESTE = ("[DELIVERED] lane myia-ai-01:CoursIA-2 -- PR #27242 -- "
                      "paths: scripts/coordination/tapis_diff.py -- reste la "
                      "tranche de test")


def _preuve_cumul(numero: int) -> Preuve:
    if numero == 27243:
        return _preuve(["scripts/tests/test_tapis_diff.py"], "MERGED", True)
    return _preuve(["scripts/coordination/tapis_diff.py"], "MERGED", True)


def test_une_issue_livree_en_deux_tranches_est_livree():
    """L'union des diffs de deux PRs couvre l'attribution (#26364).

    Mesure d'origine, 21/12 cycle c0394 : 4 issues sur 15 etaient livrees ET
    mergees mais restaient servies, parce que la seconde tranche ne couvrait
    pas seule l'attribution. Le cumul des diffs doit fermer ce trou.
    """
    commentaires = _issue(TRANCHE_MOTEUR,
                          autres=[ATTRIBUTION_CUMUL, TRANCHE_TEST])["comments"]
    e, rendu = _decider(commentaires, preuve=_preuve_cumul)
    assert rendu == "LIVREE", e.notes
    assert "cumul" in e.motif
    assert "#27242" in e.motif and "#27243" in e.motif


def test_une_seule_livraison_garde_le_verdict_unitaire():
    commentaires = _issue(MARQUEUR, autres=[ATTRIBUTION_EGALE])["comments"]
    e, rendu = _decider(commentaires)
    assert rendu == "LIVREE", e.notes
    assert "cumul" not in e.motif


def test_une_tranche_non_fusionnee_empeche_le_cumul():
    def preuve(numero: int) -> Preuve:
        if numero == 27243:
            return _preuve(["scripts/tests/test_tapis_diff.py"], "CLOSED", False)
        return _preuve_cumul(numero)

    commentaires = _issue(TRANCHE_MOTEUR,
                          autres=[ATTRIBUTION_CUMUL, TRANCHE_TEST])["comments"]
    e, rendu = _decider(commentaires, preuve=preuve)
    assert rendu is None
    assert any("fermee sans fusion" in n for n in e.notes)


def test_une_tranche_sans_diff_empeche_le_cumul():
    def preuve(numero: int):
        return None if numero == 27243 else _preuve_cumul(numero)

    commentaires = _issue(TRANCHE_MOTEUR,
                          autres=[ATTRIBUTION_CUMUL, TRANCHE_TEST])["comments"]
    e, rendu = _decider(commentaires, preuve=preuve)
    assert rendu is None
    assert any("diff absent ou illisible" in n for n in e.notes)


def test_l_attribution_inconnue_ou_globale_ne_passe_pas_par_le_cumul():
    inconnue = _issue(TRANCHE_MOTEUR, autres=[TRANCHE_TEST])["comments"]
    e, rendu = _decider(inconnue, preuve=_preuve_cumul)
    assert rendu is None
    assert any("attribution inconnue" in n for n in e.notes)

    globale = _issue(TRANCHE_MOTEUR,
                     autres=[CLAIM_GLOBAL, TRANCHE_TEST])["comments"]
    e, rendu = _decider(globale, preuve=_preuve_cumul)
    assert rendu is None
    assert any("attribution globale" in n for n in e.notes)


def test_le_cumul_est_portee_par_un_module_pur():
    from coordination import tapis_cumul

    assert tapis_cumul.verdict_cumule.__module__ == "coordination.tapis_cumul"
    code, detail = tapis_cumul.verdict_cumule(
        [TRANCHE_MOTEUR, TRANCHE_TEST], _preuve_cumul,
        PERIMETRE_ATTRIBUE)
    assert code == td.COUVRE, detail


def test_reste_annonce_sur_une_tranche_degrade_le_cumul():
    commentaires = _issue(TRANCHE_AVEC_RESTE,
                          autres=[ATTRIBUTION_CUMUL, TRANCHE_TEST])["comments"]
    e, rendu = _decider(commentaires, preuve=_preuve_cumul)
    assert rendu is None
    assert any("nomme un reste" in n for n in e.notes)



# --- L'etat de presence sur l'artefact (#29540, mesure du 31/12) ----------

#: Une issue dont l'attribution est plus large que la tranche livree : la
#: livraison est une tranche, l'issue reste dans la rotation.
ATTRIBUTION_ETROITE = ["scripts/coordination/tapis_files.py"]
TRANCHE_ETROITE_2 = ("[DELIVERED] lane myia-ai-01:CoursIA-2 -- PR #27242 -- "
                      "paths: scripts/coordination/tapis_diff.py")
#: L'artefact suivi : le fichier de la tranche, PLUS le fichier que
#: l'attribution exige (lui est deja sur l'artefact : le manque est un ecart
#: de perimetre entre marqueurs, pas une absence de fichier).
ARTEFACT = ["scripts/coordination/tapis_diff.py",
             "scripts/coordination/tapis_files.py"]


def test_le_motif_nomme_l_etat_de_presence_sur_l_artefact():
    """Le motif « manque ... » dit l'etat MESURE sur l'artefact (#29540).

    Mesure du 31/12 : sur #29540, #17437 et #16638, les entrees que le
    motif nomme « manquantes » sont presentes sur `origin/main` (les
    renommages resolus). Le motif se lisait donc comme une absence de
    fichier, et chaque lane.Allait mesurer sur `main` ce qui y etait deja
    livre.
    """
    code, detail = td.verdict(TRANCHE_ETROITE_2,
                               _preuve(["scripts/coordination/tapis_diff.py"]),
                               ATTRIBUTION_ETROITE, artefact=ARTEFACT)
    assert code == td.TRANCHE, detail
    assert "manque scripts/coordination/tapis_files.py" in detail, "le manque est dit"
    assert "1/1 de ces entrees sont presentes dans l'arbre suivi du depot" in detail
    assert "pas une absence de fichier" in detail


def test_une_entree_absente_de_l_artefact_est_nommee_absente():
    """NEGATIF : l'etat dit est l'etat MESURE, jamais un defaut presume."""
    code, detail = td.verdict(TRANCHE_ETROITE_2,
                               _preuve(["scripts/coordination/tapis_diff.py"]),
                               ATTRIBUTION_ETROITE,
                               artefact=["scripts/coordination/tapis_diff.py"])
    assert code == td.TRANCHE, detail
    assert "0/1 de ces entrees sont presentes" in detail
    assert "absentes de l'arbre suivi : scripts/coordination/tapis_files.py" in detail


def test_sans_artefact_le_motif_ne_pretend_rien_de_l_artefact():
    """Sans mesure, le motif reste muet sur l'artefact (fail-CLOSED)."""
    code, detail = td.verdict(TRANCHE_ETROITE_2,
                               _preuve(["scripts/coordination/tapis_diff.py"]),
                               ATTRIBUTION_ETROITE)
    assert code == td.TRANCHE, detail
    assert "arbre suivi" not in detail, "aucune mesure, aucune affirmation"


def test_un_nom_renomme_est_present_sous_son_nom_courant(monkeypatch):
    """Le registre des renommages resout l'entree dans les DEUX sens (#34962)."""
    from coordination import tapis_renommages

    ancien = "MyIA.AI.Notebooks/X/ancien.ipynb"
    nouveau = "MyIA.AI.Notebooks/X/ICT-01b-nouveau-Python.ipynb"
    monkeypatch.setattr(tapis_renommages, "resoudre",
                        lambda nom, root=None: nouveau if nom == ancien else nom)
    code, detail = td.verdict(TRANCHE_ETROITE_2,
                               _preuve(["scripts/coordination/tapis_diff.py"]),
                               [ancien],
                               artefact=["scripts/coordination/tapis_diff.py", nouveau])
    assert code == td.TRANCHE, detail
    assert "1/1 de ces entrees sont presentes" in detail
    assert "absentes de l'arbre suivi" not in detail
