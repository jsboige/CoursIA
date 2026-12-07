#!/usr/bin/env python3
"""Tests du gate de fermeture d'issues check_closure_dossier.py (#17956 pt 3).

L'acceptance du dispatch, case par case :

  - dossier auto-atteste (lane = lane du Grain: livrant)      -> refuse (rc 1)
  - dossier anterieur au dernier commentaire non neutre       -> refuse (rc 1)
  - PR ouverte referencant l'issue                             -> refuse (rc 1)
  - dossier CLOSE integre                                       -> rc 0
  - dossier KEEP integre                                        -> rc 3
  - dossier absent                                              -> rc 1
  - fille citee fermee                                          -> refuse (rc 1)
  - PR citee non merged                                         -> refuse (rc 1)

Le reseau (gh) est monkeypathe au niveau de ``gh_json`` : les snapshots sont
construits a la main, seuls les controles followup/PR-citee declenchent des
appels supplementaires.
"""

import sys
import os

import pytest

sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))

import check_closure_dossier as ccd  # noqa: E402
from check_closure_dossier import (  # noqa: E402
    Dossier,
    evaluate,
    parse_dossier,
    render_template,
    validate_dossier,
    main,
    _merged_referring_prs,
)


def _comment(body, login="jsboige", created="2026-09-20T10:00:00Z"):
    return {"author": {"login": login}, "created_at": created, "body": body}


def _dossier_body(lane="myia-po-2025:CoursIA-2", issue=17900, verdict="CLOSE",
                  items=("critere A -> PR #17901",), residue="none",
                  open_prs=0, comments_reviewed=0):
    lines = [
        "[CLOSURE PREFLIGHT]",
        "schema: 1",
        f"lane: {lane}",
        f"issue: {issue}",
        f"verdict: {verdict}",
        "acceptance:",
        *(f"  - {item}" for item in items),
        f"residue: {residue}",
        f"open-prs: {open_prs}",
        f"comments-reviewed: {comments_reviewed}",
        "[/CLOSURE PREFLIGHT]",
    ]
    return "\n".join(lines)


def _snapshot(issue=17900, comments=(), merged_prs=None, open_prs=(),
              state="OPEN", crible_verdict="", crible_reason=""):
    return {
        "repo": "o/r",
        "number": issue,
        "title": "Corriger le rendu SVG",
        "state": state,
        "labels": [],
        "created_at": "2026-08-01T00:00:00Z",
        "comments": list(comments),
        "merged_prs": merged_prs if merged_prs is not None else [
            {"number": 17901, "merged_at": "2026-09-19T10:00:00Z",
             "body": "Grain: DEEP/notebook-python — lane myia-po-2024:CoursIA "
                     "-- See #17900."},
        ],
        "open_prs": list(open_prs),
        "crible_verdict": crible_verdict,
        "crible_reason": crible_reason,
    }


# --- cas nominaux de l'acceptance -------------------------------------------

def test_close_integre():
    snap = _snapshot(comments=[_comment(_dossier_body())])
    verdict, errors, dossier = evaluate(snap)
    assert verdict == "CLOSE"
    assert errors == []
    assert dossier.fields["lane"] == "myia-po-2025:CoursIA-2"


def test_fleet_app_identity_is_an_accepted_dossier_author():
    """#17437: this gate accepts the same dossier authors as the adjoint gate.

    Both read the AUTHOR of the same kind of dossier, from the same organ
    (``gh_identity.ACCEPTED_DOSSIER_AUTHORS``). Widening only one would let a
    lane's merge dossier through while its closure dossier is refused -- a
    half-migration whose failure surfaces at the last step, on the issue that
    was about to be closed.
    """
    for lane in ccd.gh_identity.APP_DOSSIER_LANES:
        login = f"{ccd.gh_identity.APP_LOGIN_PREFIX}{lane}[bot]"
        snap = _snapshot(comments=[_comment(_dossier_body(), login=login)])
        verdict, errors, _ = evaluate(snap)
        assert verdict == "CLOSE", f"{login}: {errors}"
        assert errors == [], f"{login}: {errors}"


def test_app_shaped_login_outside_the_frozen_lanes_is_refused():
    """The set is CLOSED: a login that only looks like a fleet App is refused."""
    for login in (
        "coursia-lane-po-2099[bot]",  # unknown lane
        "coursia-lane-po-2024",       # right lane, no App suffix
        "coursia-lane-po-204[bot]",   # prefix of a real lane
    ):
        snap = _snapshot(comments=[_comment(_dossier_body(), login=login)])
        _, errors, _ = evaluate(snap)
        assert any(
            "is not an accepted dossier author" in e for e in errors
        ), f"{login}: {errors}"


def test_keep_integre(monkeypatch):
    monkeypatch.setattr(ccd, "gh_json", lambda args: {
        "number": 17910, "state": "OPEN"})
    snap = _snapshot(comments=[
        _comment(_dossier_body(verdict="KEEP", residue="followup #17910"))])
    verdict, errors, _ = evaluate(snap)
    assert verdict == "KEEP"
    assert errors == []


def test_no_dossier():
    snap = _snapshot(comments=[_comment("un commentaire ordinaire")])
    verdict, errors, _ = evaluate(snap)
    assert verdict == "NO-DOSSIER"
    assert any("no [CLOSURE PREFLIGHT]" in e for e in errors)


def test_auto_atteste_par_grain_de_la_pr_livrante():
    # La lane du dossier est celle du Grain: de la PR merged qui reference
    # l'issue : elle atteste son propre travail -> refuse.
    snap = _snapshot(comments=[
        _comment(_dossier_body(lane="myia-po-2024:CoursIA"))])
    verdict, errors, _ = evaluate(snap)
    assert verdict == "REFUSED"
    assert any("self-attestation" in e for e in errors)


def test_auto_atteste_par_delivered_de_lissue():
    # Meme refus quand la lane est celle du [DELIVERED] pose sur l'issue.
    snap = _snapshot(comments=[
        _comment("[DELIVERED] lane myia-po-2026:CoursIA -- tranche livree"),
        _comment(_dossier_body(lane="myia-po-2026:CoursIA",
                               comments_reviewed=1)),
    ])
    verdict, errors, _ = evaluate(snap)
    assert verdict == "REFUSED"
    assert any("self-attestation" in e for e in errors)


def test_stale_par_commentaire_non_neutre_posterieur():
    # Un humain reprend la discussion apres le dossier : perime.
    snap = _snapshot(comments=[
        _comment(_dossier_body(), created="2026-09-20T10:00:00Z"),
        _comment("En fait le critere B n'est pas satisfait",
                 created="2026-09-21T09:00:00Z"),
    ])
    verdict, errors, _ = evaluate(snap)
    assert verdict == "REFUSED"
    assert any("postdates it" in e for e in errors)


def test_commentaire_neutre_posterieur_ne_perime_pas():
    # Le bloc d'un autre dossier (grammaire adjoint) est neutre : il ne
    # perime pas le dossier de fermeture.
    snap = _snapshot(comments=[
        _comment(_dossier_body(), created="2026-09-20T10:00:00Z"),
        _comment("[ADJOINT PREFLIGHT]\nschema: 1\n[/ADJOINT PREFLIGHT]",
                 created="2026-09-21T09:00:00Z"),
    ])
    verdict, errors, _ = evaluate(snap)
    assert verdict == "CLOSE"
    assert errors == []


def test_commentaire_renvoi_du_collant_ne_perime_pas():
    # #15511 : le renvoi d'un doublon fusionne (marqueur principal retire,
    # contenu porte par le collant canonique) n'est jamais supprime : il vit
    # dans le fil et ne doit pas perimer un dossier de fermeture.
    # Le marqueur est neutre quel que soit son auteur -- meme contrat que le
    # marqueur principal, et meme exigence que les autres formes marker-gardees
    # de la liste. Le cas `jsboige` est le discriminant : un login non-bot
    # passe par la liste de marqueurs, la ou le predicat d'auteur l'aurait
    # laisse perimer le dossier.
    forward = (
        "<!-- coursia:advisory-sticky:forwarded -->\n\n"
        "*Ce commentaire a ete fusionne dans le commentaire collant "
        "canonique (id 4242) : ses sections y sont integrees.*\n"
    )
    for login in ("github-actions[bot]", "jsboige"):
        snap = _snapshot(comments=[
            _comment(_dossier_body(), created="2026-09-20T10:00:00Z"),
            _comment(forward, login=login, created="2026-09-21T09:00:00Z"),
        ])
        verdict, errors, _ = evaluate(snap)
        assert verdict == "CLOSE", f"{login}: {errors}"
        assert errors == [], f"{login}: {errors}"


# --- #30054 : marqueurs de protocole neutres pour la posteriorite -----------

def test_released_posterieur_ne_perime_pas():
    # #30054 : une liberation de claim ne change pas l'etat du depot.
    # Login humain (non-bot) : le predicat d'auteur ne peut pas masquer le
    # defaut, seule la liste de marqueurs le fait.
    snap = _snapshot(comments=[
        _comment(_dossier_body(), created="2026-09-20T10:00:00Z"),
        _comment("[RELEASED] lane myia-po-2023:CoursIA -- grain repris",
                 created="2026-09-21T09:00:00Z"),
    ])
    verdict, errors, _ = evaluate(snap)
    assert verdict == "CLOSE"
    assert not any("dossier is stale" in e for e in errors)
    assert errors == [], errors


def test_claimed_posterieur_ne_perime_pas():
    # #30054 : un claim est de la tenue de protocole, pas un fait sur le depot.
    snap = _snapshot(comments=[
        _comment(_dossier_body(), created="2026-09-20T10:00:00Z"),
        _comment("[CLAIMED] lane myia-po-2023:CoursIA -- verification",
                 created="2026-09-21T09:00:00Z"),
    ])
    verdict, errors, _ = evaluate(snap)
    assert verdict == "CLOSE"
    assert not any("dossier is stale" in e for e in errors)
    assert errors == [], errors


def test_info_secretary_posterieur_ne_perime_pas():
    # #30054 : la ligne de visite du secretariat ne perime pas un dossier.
    snap = _snapshot(comments=[
        _comment(_dossier_body(), created="2026-09-20T10:00:00Z"),
        _comment("[INFO][SECRETARY] c0588 : urne balayee",
                 created="2026-09-21T09:00:00Z"),
    ])
    verdict, errors, _ = evaluate(snap)
    assert verdict == "CLOSE"
    assert not any("dossier is stale" in e for e in errors)
    assert errors == [], errors


def test_delivered_posterieur_perime_toujours():
    # #30054 : choix volontaire -- une livraison est un fait sur le depot
    # (elle peut ajouter une PR que le dossier ne mesure pas). Lane distincte
    # de celle du dossier pour ne pas melanger avec l'auto-attestation.
    snap = _snapshot(comments=[
        _comment(_dossier_body(), created="2026-09-20T10:00:00Z"),
        _comment("[DELIVERED] lane myia-po-2026:CoursIA -- tranche livree",
                 created="2026-09-21T09:00:00Z"),
    ])
    verdict, errors, _ = evaluate(snap)
    assert verdict == "REFUSED"
    assert any("dossier is stale" in e for e in errors), errors


def test_commentaire_libre_posterieur_perime_toujours():
    # Controle negatif : une reprise de discussion humaine perime encore le
    # dossier (#30054 n'elargit pas la neutralite aux commentaires libres).
    snap = _snapshot(comments=[
        _comment(_dossier_body(), created="2026-09-20T10:00:00Z"),
        _comment("Le critere B reste ouvert, je reprends le fil.",
                 created="2026-09-21T09:00:00Z"),
    ])
    verdict, errors, _ = evaluate(snap)
    assert verdict == "REFUSED"
    assert any("dossier is stale" in e for e in errors), errors


# --- latest-wins : seul le dernier dossier compte (#18095) -------------------

def test_dossier_malforme_puis_dossier_valide_ferme():
    # Controle positif (forme #16916) : un premier dossier malforme ne masque
    # plus le dossier correct poste apres lui.
    malformed = _dossier_body().replace("residue: none\n", "")
    snap = _snapshot(comments=[
        _comment(malformed, created="2026-09-20T10:00:00Z"),
        _comment(_dossier_body(comments_reviewed=1),
                 created="2026-09-21T10:00:00Z"),
    ])
    verdict, errors, dossier = evaluate(snap)
    assert verdict == "CLOSE"
    assert errors == []
    assert dossier.comment_index == 1


def test_dossier_valide_puis_dossier_malforme_refuse():
    # Controle negatif : le dernier dossier fait foi, meme malforme -- un
    # dossier valide plus ancien ne le rattrape pas.
    malformed = _dossier_body(comments_reviewed=1).replace("residue: none\n", "")
    snap = _snapshot(comments=[
        _comment(_dossier_body(), created="2026-09-20T10:00:00Z"),
        _comment(malformed, created="2026-09-21T10:00:00Z"),
    ])
    verdict, errors, dossier = evaluate(snap)
    assert verdict == "REFUSED"
    assert any("missing fields: residue" in e for e in errors)
    assert dossier.comment_index == 1


def test_keep_puis_close_rend_close(monkeypatch):
    monkeypatch.setattr(ccd, "gh_json", lambda args: {
        "number": 17910, "state": "OPEN"})
    snap = _snapshot(comments=[
        _comment(_dossier_body(verdict="KEEP", residue="followup #17910"),
                 created="2026-09-20T10:00:00Z"),
        _comment(_dossier_body(comments_reviewed=1),
                 created="2026-09-21T10:00:00Z"),
    ])
    verdict, errors, _ = evaluate(snap)
    assert verdict == "CLOSE"
    assert errors == []


def test_close_puis_keep_rend_keep(monkeypatch):
    # Symetrique : un KEEP recent retire un CLOSE plus ancien.
    monkeypatch.setattr(ccd, "gh_json", lambda args: {
        "number": 17910, "state": "OPEN"})
    snap = _snapshot(comments=[
        _comment(_dossier_body(), created="2026-09-20T10:00:00Z"),
        _comment(_dossier_body(verdict="KEEP", residue="followup #17910",
                               comments_reviewed=1),
                 created="2026-09-21T10:00:00Z"),
    ])
    verdict, errors, _ = evaluate(snap)
    assert verdict == "KEEP"
    assert errors == []


def test_pr_ouverte_referencant_lissue_refuse():
    # Le contrat dit open-prs: 0 ; le live en trouve une -> perime.
    snap = _snapshot(comments=[_comment(_dossier_body())], open_prs=[18050])
    verdict, errors, _ = evaluate(snap)
    assert verdict == "REFUSED"
    assert any("open-prs is stale" in e for e in errors)


def test_fille_citee_fermee_refuse(monkeypatch):
    monkeypatch.setattr(ccd, "gh_json", lambda args: {
        "number": 17910, "state": "CLOSED"})
    snap = _snapshot(comments=[
        _comment(_dossier_body(residue="followup #17910"))])
    verdict, errors, _ = evaluate(snap)
    assert verdict == "REFUSED"
    assert any("followup #17910 is CLOSED" in e for e in errors)


def test_pr_citee_non_merged_refuse(monkeypatch):
    def fake_gh_json(args):
        # La resolution issue/PR (#18323) precede le pr view : #18002 est
        # bien une PR (cle pull_request presente).
        if args[0] == "api":
            assert args[1] == "repos/o/r/issues/18002", args
            return {"number": 18002, "state": "OPEN",
                    "pull_request": {"url": "x"}}
        assert args[:2] == ["pr", "view"], args
        return {"state": "OPEN", "mergedAt": None}
    monkeypatch.setattr(ccd, "gh_json", fake_gh_json)
    snap = _snapshot(comments=[
        _comment(_dossier_body(items=("critere A -> PR #18002",)))])
    verdict, errors, _ = evaluate(snap)
    assert verdict == "REFUSED"
    assert any("#18002 is not MERGED" in e for e in errors)


def test_issue_citee_dans_la_preuve_ne_crash_pas(monkeypatch):
    # #18323 : citer l'issue d'audit dans sa propre preuve (« verdict de
    # l'audit #16834 ») faisait echouer gh pr view -> UNKNOWN pour tout le
    # dossier. Une reference d'issue n'est pas une PR citee : elle sort du
    # controle « PRs citees : toutes MERGED ». #17901 couvre le critere via
    # le raccourci merged_prs.
    def fake_gh_json(args):
        assert args[0] == "api" and args[1] == "repos/o/r/issues/16834", args
        return {"number": 16834, "state": "OPEN"}  # pas de cle pull_request
    monkeypatch.setattr(ccd, "gh_json", fake_gh_json)
    snap = _snapshot(comments=[
        _comment(_dossier_body(
            items=("critere A -> verdict de l'audit #16834 "
                   "et PR #17901",)))])
    verdict, errors, _ = evaluate(snap)
    assert verdict == "CLOSE"
    assert errors == []


def test_numero_cite_introuvable_reste_fail_closed(monkeypatch):
    # Une erreur reseau/404 sur la resolution du #N cite lève RuntimeError :
    # c'est sweep()/main() qui la convertissent en UNKNOWN (fail-closed
    # conserve, #18323 exigence 2) -- evaluate ne l'avale jamais.
    def boom(args):
        raise RuntimeError("gh: Not Found (HTTP 404)")
    monkeypatch.setattr(ccd, "gh_json", boom)
    snap = _snapshot(comments=[
        _comment(_dossier_body(items=("critere A -> PR #404404",)))])
    with pytest.raises(RuntimeError):
        evaluate(snap)


def test_pr_citee_deja_dans_les_merged_ne_requete_pas(monkeypatch):
    # #17901 est dans merged_prs : aucun appel gh supplementaire.
    def boom(args):
        raise AssertionError(f"appel gh inattendu: {args}")
    monkeypatch.setattr(ccd, "gh_json", boom)
    snap = _snapshot(comments=[_comment(_dossier_body())])
    verdict, errors, _ = evaluate(snap)
    assert verdict == "CLOSE"


# --- controleurs secondaires --------------------------------------------------

def test_commentsReviewed_stale():
    # Le dossier pretend avoir lu 3 commentaires alors qu'il est le 1er : la
    # lecture n'etait pas complete -> perime.
    snap = _snapshot(comments=[_comment(_dossier_body(comments_reviewed=3))])
    verdict, errors, _ = evaluate(snap)
    assert verdict == "REFUSED"
    assert any("comments-reviewed is stale" in e for e in errors)


def test_lane_hors_flotte_refusee():
    snap = _snapshot(comments=[
        _comment(_dossier_body(lane="some-lane:nowhere"))])
    verdict, errors, _ = evaluate(snap)
    assert verdict == "REFUSED"
    assert any("qualifying cluster lanes" in e for e in errors)


def test_issue_fermee_hors_champ():
    snap = _snapshot(state="CLOSED", comments=[_comment(_dossier_body())])
    verdict, errors, _ = evaluate(snap)
    assert verdict == "REFUSED"
    assert any("state must be OPEN" in e for e in errors)


# --- parseur ------------------------------------------------------------------

def test_parse_dossier_sans_marqueur_fermant():
    # c.5849452860 : les dossiers de production finissent le commentaire sans
    # marqueur fermant -- accepte, il n'y a rien a delimiter. Toute prose
    # residuelle erre par elle-meme : voir le test suivant.
    body = _dossier_body().replace("[/CLOSURE PREFLIGHT]", "")
    dossier, errors = parse_dossier(body, 0, "jsboige")
    assert dossier is not None
    assert errors == []


def test_parse_dossier_sans_marqueur_prose_residuelle_refusee():
    # Sans marqueur fermant, RIEN n'est ignore : une ligne de prose apres le
    # dernier champ erreur -- le dossier ne peut pas maquiller sa suite.
    body = _dossier_body().replace("[/CLOSURE PREFLIGHT]", "")
    body += "\nMerci de valider ce dossier."
    dossier, errors = parse_dossier(body, 0, "jsboige")
    assert dossier is not None
    assert any("malformed line" in e for e in errors)


def test_parse_dossier_item_sans_fleche():
    body = _dossier_body(items=("critere sans preuve",))
    dossier, errors = parse_dossier(body, 0, "jsboige")
    assert not errors  # structurellement valide...
    errs = validate_dossier(dossier, _snapshot(comments=[_comment(body)]))
    assert any("lacks '->'" in e for e in errs)  # ...mais refuse au controle


def test_parse_dossier_champ_inconnu():
    body = _dossier_body().replace("residue: none", "residue: none\nextra: x")
    _, errors = parse_dossier(body, 0, "jsboige")
    assert any("unknown fields: extra" in e for e in errors)


def test_parse_dossier_champ_manquant():
    body = _dossier_body().replace("open-prs: 0\n", "")
    _, errors = parse_dossier(body, 0, "jsboige")
    assert any("missing fields: open-prs" in e for e in errors)


def test_parse_dossier_prose_apres_marqueur_ignoree():
    body = _dossier_body() + "\nProse humaine post-dossier : ignoree."
    dossier, errors = parse_dossier(body, 0, "jsboige")
    assert errors == []
    assert dossier.fields["verdict"] == "CLOSE"


def test_residue_waiver_syntaxe():
    body = _dossier_body(residue="waiver: arbitrage user 2026-09-26, issue #X")
    dossier, errors = parse_dossier(body, 0, "jsboige")
    assert errors == []
    errs = validate_dossier(dossier, _snapshot(comments=[_comment(body)]))
    assert not any("residue" in e for e in errs)


# --- gabarit et codes de sortie -----------------------------------------------

def test_template_rend_les_champs_mecaniques():
    snap = _snapshot(comments=[_comment("x"), _comment("y")])
    out = render_template(snap, "myia-po-2026:CoursIA-3")
    assert out.startswith("[CLOSURE PREFLIGHT]")
    assert "[/CLOSURE PREFLIGHT]" in out
    assert "lane: myia-po-2026:CoursIA-3" in out
    assert "issue: 17900" in out
    assert "open-prs: 0" in out
    assert "comments-reviewed: 2" in out
    assert "REPLACE_WITH_CLOSE_OR_KEEP" in out


def test_template_rempli_tel_quel_se_parse():
    """Remplir chaque REPLACE_WITH sur place doit donner un dossier valide :
    l'item d'acceptation est rendu sous `acceptance:`, pas apres
    `comments-reviewed` (#18480 : le gabarit rempli sur place etait refuse)."""
    snap = _snapshot(comments=[_comment("x")])
    out = render_template(snap, "myia-po-2026:CoursIA-3")
    filled = (out
              .replace("REPLACE_WITH_CLOSE_OR_KEEP", "CLOSE")
              .replace("REPLACE_WITH_none_OR_followup_#M_OR_waiver:_<motif daté>",
                       "none")
              .replace("REPLACE_WITH <critère du body> -> <PR#/commit/fichier:ligne>",
                       "critere du body -> #17901"))
    assert "REPLACE" not in filled
    dossier, errors = parse_dossier(filled, 0, "jsboige")
    assert errors == []
    assert dossier.fields["verdict"] == "CLOSE"


def test_main_rc_close_0_keep_3_refuse_1_inconnu_2(monkeypatch, capsys):
    close_snap = _snapshot(comments=[_comment(_dossier_body())])
    keep_snap = _snapshot(comments=[
        _comment(_dossier_body(verdict="KEEP"))])
    refused_snap = _snapshot(comments=[
        _comment(_dossier_body(lane="myia-po-2024:CoursIA"))])

    def routing(repo, number=None, **kw):
        return {
            17900: close_snap,
            17901: keep_snap,
            17902: refused_snap,
        }[number]

    monkeypatch.setattr(ccd, "load_snapshot", routing)
    assert main(["17900"]) == 0
    assert main(["17901"]) == 3
    assert main(["17902"]) == 1

    def boom(*a, **kw):
        raise RuntimeError("gh: rate limit")
    monkeypatch.setattr(ccd, "load_snapshot", boom)
    assert main(["17900"]) == 2
    capsys.readouterr()  # vide la sortie pour les asserts suivants


if __name__ == "__main__":
    import pytest
    sys.exit(pytest.main([__file__, "-v"]))


# --- c.5849452860 : rejeu des temoins historiques + trajet de collecte ------

def test_issue_fermee_refusee_sans_replay():
    # Par defaut le gate reste fail-closed : une issue FERMEE ne peut pas
    # recevoir de verdict actionnable.
    snap = _snapshot(state="CLOSED", comments=[_comment(_dossier_body())])
    verdict, errors, _ = evaluate(snap)
    assert verdict == "REFUSED"
    assert any("must be OPEN" in e for e in errors)


def test_replay_issue_fermee_validee():
    # --replay valide post-hoc un temoin deja FERME : l'etat OPEN n'est plus
    # exige (c.5849452860 -- les deux temoins historiques du dispatch).
    snap = _snapshot(state="CLOSED", comments=[_comment(_dossier_body())])
    verdict, errors, _ = evaluate(snap, replay=True)
    assert verdict == "CLOSE"
    assert errors == []


def test_replay_compte_rendu_fermeture_ne_perime_pas():
    # Mesure temoins : le compte-rendu de fermeture du coordinateur suit le
    # dossier de 1-2 s. En rejeu ce n'est pas une reprise de discussion.
    comments = [
        _comment(_dossier_body(), created="2026-09-26T14:07:21Z"),
        _comment("Fermeture par ai-01 sur le dossier tiers [CLOSURE "
                 "PREFLIGHT] de myia-po-2025:CoursIA-2.",
                 login="myia-ai-01", created="2026-09-26T19:18:58Z"),
    ]
    snap = _snapshot(state="CLOSED", comments=comments)
    verdict, errors, _ = evaluate(snap, replay=True)
    assert verdict == "CLOSE"


def test_replay_ne_blanchit_pas_un_tiers_posterieur():
    # Le rejeu n'exempte QUE l'acteur de fermeture : un commentaire non
    # neutre d'un tiers apres le dossier perime toujours.
    comments = [
        _comment(_dossier_body(), created="2026-09-26T14:07:21Z"),
        _comment("Reprise de discussion par un worker.",
                 login="jsboige", created="2026-09-26T16:00:00Z"),
    ]
    snap = _snapshot(state="CLOSED", comments=comments)
    verdict, errors, _ = evaluate(snap, replay=True)
    assert verdict == "REFUSED"
    assert any("postdates" in e for e in errors)


def test_merged_referring_prs_lit_le_body_sans_jq(monkeypatch):
    # c.5849452860 : gh --jq .body rend du TEXTE BRUT que json.loads refuse
    # (tout temoin rendait UNKNOWN rc=2). L'organe doit requeter --json body
    # et lire la cle -- le test capture les ARGS emis.
    import subprocess as _sp
    import json as _json
    timeline = [_json.dumps([{
        "event": "cross-referenced",
        "source": {"issue": {"number": 17901,
                             "pull_request": {"merged_at": "2026-09-19T10:00:00Z"}}},
    }])]
    seen = {}

    class _P:
        def __init__(self, stdout, returncode=0):
            self.stdout = stdout
            self.returncode = returncode

    def fake_run(args, **kwargs):
        tail = tuple(args[1:])
        seen[tail[:3]] = tail
        if tail[0] == "api":
            return _P("".join(timeline))
        if tail[:2] == ("pr", "view"):
            assert "--jq" not in tail, (
                "--jq .body rend du texte brut que json.loads refuse "
                "(c.5849452860)")
            return _P(_json.dumps({"body": "Grain: DEEP/lean -- See #17900."}))
        return _P("", returncode=1)

    monkeypatch.setattr(_sp, "run", fake_run)
    prs = ccd._merged_referring_prs("o/r", 17900)
    assert len(prs) == 1
    assert prs[0]["body"].startswith("Grain:")
    assert prs[0]["number"] == 17901


def test_merged_referring_prs_resout_une_reference_cross_repo(monkeypatch):
    # #17301, mesure 2026-09-28 : MyIntelligenceAgency/Z3.Linq#31 (merged)
    # reference l'issue -> l'organe resout toute cross-ref dans le depot SOURCE,
    # sinon gh rend "Could not resolve to a PullRequest" sur le depot cible et
    # le template crash (blocage Lot D #18140).
    import subprocess as _sp
    import json as _json
    # Payload reel mesure sur #17301 : le depot vit dans
    # source.issue.repository.full_name (source.repository est None).
    timeline = [_json.dumps([{
        "event": "cross-referenced",
        "source": {"issue": {"number": 31,
                             "repository": {"full_name": "MyIntelligenceAgency/Z3.Linq"},
                             "pull_request": {"merged_at": "2026-09-23T18:39:12Z"}}},
    }])]
    seen = {}

    class _P:
        def __init__(self, stdout, returncode=0):
            self.stdout = stdout
            self.returncode = returncode

    def fake_run(args, **kwargs):
        tail = tuple(args[1:])
        if tail[0] == "api":
            return _P("".join(timeline))
        if tail[:2] == ("pr", "view"):
            seen[("--repo",)] = tail
            assert "--repo" in tail and "MyIntelligenceAgency/Z3.Linq" in tail, (
                "la PR cross-ref doit etre resolue dans son depot source, "
                "pas dans le depot cible")
            return _P(_json.dumps({"body": "Grain: DEEP/lean -- lane myia-po-2024:CoursIA"}))
        return _P("", returncode=1)

    monkeypatch.setattr(_sp, "run", fake_run)
    prs = ccd._merged_referring_prs("jsboige/CoursIA", 17301)
    assert len(prs) == 1
    assert prs[0]["number"] == 31
    assert prs[0]["repo"] == "MyIntelligenceAgency/Z3.Linq"


def test_pr_cross_repo_ne_satisfait_pas_le_raccourci_des_prs_citees(monkeypatch):
    # Un #N nu dans le dossier designe une PR du depot CIBLE : une PR de meme
    # numero venue d'un depot soeur ne doit pas court-circuiter la verification
    # (le dossier citerait #31 sans preuve que la PR 31 du depot cible existe).
    def fake_gh_json(args):
        if args[0] == "api":
            assert args[1] == "repos/o/r/issues/31", args
            return {"number": 31, "state": "OPEN",
                    "pull_request": {"url": "x"}}  # PR 31 existe dans o/r
        assert args[:2] == ["pr", "view"], f"appel gh inattendu: {args}"
        assert args[args.index("--repo") + 1] == "o/r", (
            "le numero nu doit etre verifie dans le depot cible")
        return {"state": "OPEN", "mergedAt": None}  # PR 31 de o/r : non merged

    monkeypatch.setattr(ccd, "gh_json", fake_gh_json)
    snap = _snapshot(
        comments=[_comment(_dossier_body(items=("critere A -> PR #31",)))],
        merged_prs=[
            {"number": 31, "merged_at": "2026-09-23T18:39:12Z",
             "repo": "MyIntelligenceAgency/Z3.Linq",
             "body": "Grain: DEEP/lean -- lane myia-po-2024:CoursIA"},
        ],
    )
    verdict, errors, _ = evaluate(snap)
    assert verdict == "REFUSED"
    assert any("cited PR #31 is not MERGED" in e for e in errors)


# --- _merged_referring_prs : body depuis timeline -----------------------------

def test_merged_referring_prs_lit_body_depuis_timeline(monkeypatch):
    """Le body d'une PR mergée doit être lu depuis la timeline (source.issue.body)
    quand il est présent, sans `gh pr view` supplémentaire.

    Mesure : sur #15578, 555 references = 4 min de latence eliminees (1 appel
    gh api de moins par referencee). Ce test verifie le fast-path.
    """
    timeline = [
        {"event": "cross-referenced",
         "source": {"type": "issue",
                    "issue": {"number": 17901,
                              "body": "Grain: DEEP/notebook-python -- lane X",
                              "pull_request": {"merged_at": "2026-09-19T10:00:00Z"},
                              "repository": {"full_name": "o/r"}}}},
    ]
    def fake_gh_json(args):
        assert args[0] == "api", f"appel inattendu: {args}"
        return timeline
    monkeypatch.setattr(ccd, "gh_json", fake_gh_json)
    out = _merged_referring_prs("o/r", 15578)
    assert len(out) == 1
    assert out[0]["number"] == 17901
    assert out[0]["merged_at"] == "2026-09-19T10:00:00Z"
    assert out[0]["repo"] == "o/r"
    assert out[0]["body"] == "Grain: DEEP/notebook-python -- lane X"


def test_merged_referring_prs_fallback_gh_pr_view_si_body_absent(monkeypatch):
    """Si la timeline ne porte pas le body (PR tres ancienne ou depot soeur
    tronque), fallback explicite vers `gh pr view --json body`.
    Defense en profondeur : ne JAMAIS perdre un body qu'on avait avant ce fix.
    """
    timeline = [
        {"event": "cross-referenced",
         "source": {"type": "issue",
                    "issue": {"number": 17901,
                              "pull_request": {"merged_at": "2026-09-19T10:00:00Z"},
                              "repository": {"full_name": "o/r"}}}}  # body absent
    ]
    calls = []
    def fake_gh_json(args):
        calls.append(args[:2])
        if args[0] == "api":
            return timeline
        if args[:2] == ["pr", "view"]:
            return {"body": "Body depuis fallback"}
        raise AssertionError(f"appel inattendu: {args}")
    monkeypatch.setattr(ccd, "gh_json", fake_gh_json)
    out = _merged_referring_prs("o/r", 15578)
    assert len(out) == 1
    assert out[0]["body"] == "Body depuis fallback"
    # On a bien appele gh pr view en fallback
    assert ["pr", "view"] in [c[:2] for c in calls]


def test_merged_referring_prs_ignore_les_cross_ref_non_merged(monkeypatch):
    """Un cross-reference sans pull_request.merged_at ne doit pas être inclus.
    Verifie qu'on ne perd pas le filtre existant en ajoutant le fast-path.
    """
    timeline = [
        {"event": "cross-referenced",
         "source": {"type": "issue",
                    "issue": {"number": 17901,
                              "body": "Pas mergé",
                              "pull_request": {"merged_at": None},
                              "repository": {"full_name": "o/r"}}}},
        {"event": "commented"},  # autre event, ignoré
    ]
    def fake_gh_json(args):
        return timeline
    monkeypatch.setattr(ccd, "gh_json", fake_gh_json)
    out = _merged_referring_prs("o/r", 15578)
    assert out == []



def test_delivering_lanes_refuse_le_point_final_de_phrase():
    """#15864 (mesure #14549, 2026-10-09) -- un marqueur ponctue doit reduire a
    la lane REELLE : sinon une lane nommee uniquement sous forme ponctuee est
    absente de l'ensemble d'exclusion et son dossier d'auto-attestation passe
    le gate. Instance mesuree : `myia-po-2023:CoursIA-2.` dans delivering_lanes."""
    snap = _snapshot(
        comments=[_comment("[DELIVERED] lane myia-po-2023:CoursIA-2. "
                           "Tranche livree, voir PR.")],
        merged_prs=[
            {"number": 17901, "merged_at": "2026-09-19T10:00:00Z",
             "body": "Grain: DEEP/notebook-python — lane myia-po-2024:CoursIA. "
                     "-- See #17900."},
        ],
    )
    lanes = ccd.delivering_lanes(snap)
    assert "myia-po-2023:CoursIA-2" in lanes
    assert "myia-po-2024:CoursIA" in lanes
    assert not any(ln.endswith(".") for ln in lanes), sorted(lanes)


# --- #21818 : l'auteur d'un dossier lu en GraphQL, compare en orthographe REST


def test_normalisation_rend_une_app_graphql_en_orthographe_rest():
    """GraphQL rend le login d'un acteur de type `Bot` SANS le suffixe
    `[bot]` ; REST le rend AVEC. La normalisation unique remet les deux
    surfaces d'accord sur la forme canonique."""
    gh = ccd.gh_identity
    assert gh.normalize_author_login(
        {"login": "coursia-lane-po-2026", "__typename": "Bot"}
    ) == "coursia-lane-po-2026[bot]"
    assert gh.normalize_author_login(
        {"login": "coursia-lane-po-2026[bot]", "type": "Bot"}
    ) == "coursia-lane-po-2026[bot]"
    assert gh.normalize_author_login(
        {"login": "jsboige", "__typename": "User"}
    ) == "jsboige"
    # Un auteur dont le type est inconnu n'est pas un bot : le doute profite
    # au refus, pas a l'acceptation.
    assert gh.normalize_author_login({"login": "coursia-lane-po-2026"}) == (
        "coursia-lane-po-2026")
    assert gh.author_is_bot({"login": "x"}) is False
    assert gh.author_is_bot({"login": "x", "__typename": "Bot"}) is True
    assert gh.author_is_bot({"login": "x", "type": "Bot"}) is True
    assert gh.author_is_bot({"login": "x", "__typename": "User"}) is False


def test_un_compte_utilisateur_homonyme_est_refuse():
    """Le suffixe n'est reconstruit que si le TYPE de l'acteur est `Bot`.
    Un compte UTILISATEUR nomme comme le slug de l'App
    ("coursia-lane-po-2026", sans suffixe) doit donc rester refuse : c'est
    le controle negatif du correctif."""
    gh = ccd.gh_identity
    assert gh.normalize_author_login(
        {"login": "coursia-lane-po-2026", "__typename": "User"}
    ) == "coursia-lane-po-2026"
    assert gh.is_accepted_dossier_author(
        {"login": "coursia-lane-po-2026", "__typename": "User"}) is False
    assert gh.is_accepted_dossier_author(
        {"login": "coursia-lane-po-2026", "__typename": "Bot"}) is True
    assert gh.is_accepted_dossier_author(
        {"login": "coursia-lane-po-2026[bot]", "type": "Bot"}) is True


def test_comptes_humains_non_regresses():
    """Non-regression : le login partage reste accepte, un compte humain
    quelconque reste refuse."""
    gh = ccd.gh_identity
    assert gh.is_accepted_dossier_author(
        {"login": "jsboige", "type": "User"}) is True
    assert gh.is_accepted_dossier_author(
        {"login": "quelquun-dautre", "type": "User"}) is False
    assert gh.is_accepted_dossier_author(
        {"login": "coursia-lane-po-2099[bot]", "type": "Bot"}) is False


def test_le_gate_accepte_un_dossier_signe_par_une_app_lue_en_rest(monkeypatch):
    """Chemin de lecture reel : `_issue_comments` (REST) normalise l'auteur,
    et le gate accepte ensuite le dossier signe sous une App de lane."""
    rows = [{
        "user": {"login": "coursia-lane-po-2026[bot]", "type": "Bot"},
        "created_at": "2026-09-20T10:00:00Z",
        "body": _dossier_body(),
    }]
    monkeypatch.setattr(ccd, "gh_json", lambda args: rows)
    comments = ccd._issue_comments("o/r", 17900)
    assert comments[0]["author"]["login"] == "coursia-lane-po-2026[bot]"
    snap = _snapshot(comments=comments)
    verdict, errors, _ = evaluate(snap)
    assert verdict == "CLOSE", errors
    assert errors == [], errors


def test_le_gate_refuse_un_compte_utilisateur_homonyme(monkeypatch):
    """Meme chemin de lecture, mais l'acteur est un `User` : le suffixe n'est
    PAS reconstruit, donc le dossier est refuse."""
    rows = [{
        "user": {"login": "coursia-lane-po-2026", "type": "User"},
        "created_at": "2026-09-20T10:00:00Z",
        "body": _dossier_body(),
    }]
    monkeypatch.setattr(ccd, "gh_json", lambda args: rows)
    comments = ccd._issue_comments("o/r", 17900)
    assert comments[0]["author"]["login"] == "coursia-lane-po-2026"
    snap = _snapshot(comments=comments)
    _, errors, _ = evaluate(snap)
    assert any(
        "is not an accepted dossier author" in e for e in errors
    ), errors


def test_les_deux_gates_partagent_le_meme_point_de_normalisation():
    """Les deux gates comparent l'auteur au meme ensemble : une seule
    definition de la forme canonique, sinon l'un accepterait un dossier que
    l'autre refuse (la demi-migration dont #17437 dit le risque)."""
    import check_adjoint_prevalidation as cap
    assert cap.gh_identity is ccd.gh_identity
    assert cap.gh_identity.ACCEPTED_DOSSIER_AUTHORS is (
        ccd.gh_identity.ACCEPTED_DOSSIER_AUTHORS)


# --- #23815 point 2 : le gate aval consomme le predicat fermant ------------

def test_close_refuse_sur_partial_tranche():
    """Controle 7 : un CLOSE sur une issue que le crible amont classe
    PARTIAL_TRANCHE est refuse -- le marqueur livre une tranche, pas la
    livraison complete."""
    snap = _snapshot(
        comments=[_comment(_dossier_body())],
        crible_verdict="PARTIAL_TRANCHE",
        crible_reason="single merged PR #17901 carries no closing marker "
                      "for #17900 (See/Part of = tranche)",
    )
    verdict, errors, _ = evaluate(snap)
    assert verdict == "REFUSED"
    assert any("PARTIAL_TRANCHE" in e for e in errors), errors


def test_close_passe_sur_partial_tranche_avec_waiver():
    """Le waiver explicite leve la garde : l'arbitrage passe dans le dossier,
    lu par ai-01."""
    snap = _snapshot(
        comments=[_comment(_dossier_body(
            residue="waiver: tranche residuelle abandonnee le 2026-11-11, "
                    "arbitrage trace sur le fil"))],
        crible_verdict="PARTIAL_TRANCHE",
        crible_reason="single merged PR #17901 carries no closing marker",
    )
    verdict, errors, _ = evaluate(snap)
    assert verdict == "CLOSE", errors
    assert errors == []


def test_keep_reste_recevable_sur_partial_tranche():
    """Un KEEP sur une issue partiellement livree est correct -- le controle
    ne vise que les CLOSE."""
    snap = _snapshot(
        comments=[_comment(_dossier_body(verdict="KEEP"))],
        crible_verdict="PARTIAL_TRANCHE",
    )
    verdict, errors, _ = evaluate(snap)
    assert verdict == "KEEP", errors


def test_close_integre_inerte_sans_crible():
    """Sans cle crible (snapshot minimal), le controle reste inerte : les
    snapshots produits par load_snapshot portent toujours la cle, les
    snapshots de tests la portent quand ils testent le controle."""
    snap = _snapshot(comments=[_comment(_dossier_body())])
    snap.pop("crible_verdict")
    verdict, errors, _ = evaluate(snap)
    assert verdict == "CLOSE", errors


# --- #25894 : la panne gh du crible se propage, ne se falsifie pas ----------

def test_load_snapshot_propage_la_panne_gh_du_crible(monkeypatch):
    """Review Hermes du 11/11 (#25894) : le fail-closed annonce etait
    falsifie -- une panne gh de la lecture du body de PR se lisait comme
    un verdict PARTIAL_TRANCHE, donc un dossier CLOSE legitime REFUSED.
    strict_gh=True : load_snapshot leve GhUnavailableError, que le sweep
    traduit en UNKNOWN rc 2 (catch RuntimeError preexistant), comme le
    corps de la PR l'annoncait."""
    import verifier_cleanup as vc

    issue_view = {"number": 4242, "title": "Sujet unitaire", "state": "OPEN",
                  "labels": [], "createdAt": "2026-01-01T00:00:00Z",
                  "closedAt": None}
    monkeypatch.setattr(ccd, "gh_json", lambda args: issue_view)
    monkeypatch.setattr(ccd, "_issue_comments", lambda repo, n: [])
    monkeypatch.setattr(ccd, "_merged_referring_prs", lambda repo, n: [])
    monkeypatch.setattr(ccd, "_open_pr_refs", lambda repo, n: [])

    def fake_gh_json(args, strict=False):
        # Seule la lecture du body de PR est cassee (rc 1) : les autres
        # lectures reussissent avec des charges plausibles.
        if args[:2] == ["pr", "view"]:
            if strict:
                raise vc.GhUnavailableError("gh rc=1: pr view")
            return []
        if args[0] == "issue":
            if "comments" in args:
                return {"comments": []}
            return {"body": "Sujet unitaire"}
        if args[0] == "api":
            return [{"event": "cross-referenced", "source": {"issue": {
                "number": 999, "state": "closed",
                "pull_request": {"merged_at": "2026-11-01T00:00:00Z"},
                "repository": {"full_name": "o/r"}}}}]
        if args[0] == "search":
            return []
        raise AssertionError(f"lecture gh inattendue: {args}")

    monkeypatch.setattr(vc, "_gh_json", fake_gh_json)

    with pytest.raises(vc.GhUnavailableError):
        ccd.load_snapshot("o/r", 4242)
    # Le sweep traduit toute RuntimeError en UNKNOWN rc 2 : la propagation
    # depend de cette filiation, elle fait partie du contrat.
    assert issubclass(vc.GhUnavailableError, RuntimeError)
