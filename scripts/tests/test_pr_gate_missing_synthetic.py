#!/usr/bin/env python3
"""Tests de la classe « verdict POSTé » du détecteur de gate absent (#30051).

Séparés de ``test_pr_gate_missing.py`` quand cette classe a poussé ce fichier
au-delà du plafond de taille des scripts : la mesure fondatrice et ses témoins
vivent avec les tests qu'ils fondent. Le cœur de classification (gate absent,
bot, conflit, retarget) reste dans ``test_pr_gate_missing.py``, dont les
fabricants sont importés ici (même idiome que
``test_measure_approve_to_merge_pages.py``).

La classe est couverte de bout en bout : le verdict ``synthetic_gate``, son
label, le commentaire advisory (jamais une réserve aux yeux de B.0), et la
réécriture en place d'un ancien commentaire « absent du rollup » devenu périmé.
"""

import os
import sys
from unittest import mock

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), "ci"))

from pr_gate_missing import (  # noqa: E402
    main,
    classify,
    classify_input,
    list_open_prs,
    comment_is_stale,
    existing_comment,
    _comment_body,
)
from pr_gate_missing_texts import (  # noqa: E402
    GATE_NAME,
    COMMENT_TITLE_SYNTHETIC,
    COMMENT_TITLE_ABSENT,
    REMEDIATION_SYNTHETIC,
    REMEDIATION_RETARGET,
    REMEDIATION_BOT,
    COMMENT_MARKER_START,
)
from test_pr_gate_missing import (  # noqa: E402
    _codeql_only_rollup,
    _collector_row,
    _pr,
)


# ---------------------------------------------------------------------------
# Verdict vert POSTe -- suite etrangere, contexte requis NON satisfait (#30051)
#
# Mesure 2026-12-04 sur #30051 : `PR gate` y est present, vert, rapporte par
# l'app github-actions (15368, celle du contexte requis), sur la tete exacte --
# et la PR reste `BLOCKED` avec `mergeable=MERGEABLE` et
# `reviewDecision=APPROVED`. Le check a ete cree par l'API Checks
# (`details_url` = `.../runs/144641126563`, `external_id` vide, duree 0 s), et
# AUCUN run de `.github/workflows/pr-gate.yml` n'existe sur la tete (53 runs de
# workflow, aucun `pr-gate`). La protection de `main` n'exige qu'UN contexte
# (`PR gate`, strict=false, aucune approbation requise) : c'est donc ce
# contexte-la qui n'est pas satisfait.
#
# Population de controle : 163 PRs ouvertes base=main non brouillon --
# 0 PR `CLEAN`/`UNSTABLE` sans run REEL vert, #30051 seul cas synthetique ;
# 0 des 40 dernieres PRs mergees n'avait un `PR gate` synthetique SEUL.
# ---------------------------------------------------------------------------


def _posted_gate(details="https://github.com/jsboige/CoursIA/runs/144641126563"):
    """Forme exacte d'un check-run cree par l'API Checks (POST)."""
    return {"name": GATE_NAME, "conclusion": "success",
            "details_url": details, "external_id": ""}


def _workflow_gate():
    """Forme exacte d'un check-run de job (`/actions/runs/<id>/job/<id>`)."""
    return {"name": GATE_NAME, "conclusion": "success",
            "details_url": "https://github.com/jsboige/CoursIA/actions/runs/"
                           "47024829448/job/144031097532",
            "external_id": "28ab84c3-7cae-5feb-b331-8c33de11e7d8"}


def test_posted_gate_is_synthetic_not_has_gate():
    rollup = _codeql_only_rollup() + [_posted_gate()]
    verdict, why = classify(_pr(30051, rollup=rollup))
    assert verdict == "synthetic_gate", why


def test_workflow_gate_stays_has_gate():
    rollup = _codeql_only_rollup() + [_workflow_gate()]
    assert classify(_pr(30100, rollup=rollup))[0] == "has_gate"


def test_gate_without_details_url_is_never_reclassified():
    # Forme indeterminee (fixtures historiques, rollup sans details_url) :
    # comportement inchange, fail-open -- aucune classe nouvelle inventee.
    rollup = _codeql_only_rollup() + [{"name": GATE_NAME, "conclusion": "success"}]
    assert classify(_pr(1, rollup=rollup))[0] == "has_gate"


def test_real_gate_wins_over_a_posted_twin():
    # Un run reel existe : la classe synthetique ne s'applique pas, meme si un
    # POST traine sur la meme tete.
    rollup = _codeql_only_rollup() + [_posted_gate(), _workflow_gate()]
    assert classify(_pr(2, rollup=rollup))[0] == "has_gate"


def test_collector_carries_details_url_end_to_end():
    # La provenance voyage du collecteur au verdict : sans elle, #30051 est
    # `has_gate` (fold) et le defaut est invisible.
    calls = []

    def fake_rows(args):
        calls.append(args)
        if "/check-runs" in args[1]:
            return [_posted_gate()]
        return [_collector_row(30051)]
    with mock.patch("pr_gate_missing._gh_rows", fake_rows):
        rows = list_open_prs("jsboige/CoursIA")
    check_call = next(a for a in calls if "/check-runs" in a[1])
    assert any("details_url" in str(part) for part in check_call)
    assert classify(rows[0])[0] == "synthetic_gate"


def test_synthetic_gate_gets_its_label_and_never_dispatches():
    """Le remede automatique du sweep (POST) est INOPERANT ici : il recree le
    meme check synthetique. L'organe signale et ne dispatche pas."""
    row = classify_input(30051, "main", False, "jsboige",
                         _codeql_only_rollup() + [_posted_gate()])
    extra = {"mergeable_state": "clean", "head_sha": "e" * 40,
             "head_subject": "Add(parite,#28212): attestation",
             "base_changed_at": "2026-12-03T20:22:09Z", "last_pr_run_at": None}
    applied, bodies = [], []
    with mock.patch("pr_gate_missing.ensure_label", lambda *a, **k: None), \
         mock.patch("pr_gate_missing.list_open_prs", lambda repo: [row]), \
         mock.patch("pr_gate_missing.labeled_prs", lambda repo, label: {}), \
         mock.patch("pr_gate_missing.enrich_candidate", lambda repo, n: extra), \
         mock.patch("pr_gate_missing.existing_comment", lambda repo, n: None), \
         mock.patch("pr_gate_missing.apply_label",
                    side_effect=lambda repo, n, name, dry: applied.append(name)), \
         mock.patch("pr_gate_missing.post_comment",
                    side_effect=lambda repo, n, body, dry: bodies.append(body)), \
         mock.patch("pr_gate_missing._gh_write",
                    side_effect=lambda args, what: True) as write:
        rc = main(["--repo", "jsboige/CoursIA"])
    assert rc == 0
    assert applied == ["pr-gate-synthetic"], applied
    assert not [a for a, _ in write.call_args_list if a[0][:2] == ["workflow", "run"]]
    assert bodies and "Ne PAS re-dispatcher" in bodies[0]
    # Le gate est DANS le rollup : le titre ne dit pas « absent ».
    assert "absent du rollup" not in bodies[0] and bodies[0]
    assert COMMENT_TITLE_SYNTHETIC in bodies[0]


def test_synthetic_comment_is_not_itself_a_nit():
    """Doublon de couverture garde court : la forme marker + titre ne vaut pas
    reserve. Le parcours des trois classes est dans
    ``test_advisory_comments_are_not_nits_whatever_the_class``.
    """
    import check_unaddressed_nits as b0

    body = _comment_body(REMEDIATION_SYNTHETIC, "Cause mesuree : x",
                         COMMENT_TITLE_SYNTHETIC)
    assert b0.classify("jsboige", body) is None
    assert b0._block_emitted(body) is False


def test_synthetic_remediation_names_the_real_run_gestures():
    assert "actions/runs/" in REMEDIATION_SYNTHETIC
    assert "commit-tree" in REMEDIATION_SYNTHETIC      # push -> synchronize
    assert "gh pr close" in REMEDIATION_SYNTHETIC      # reopen -> run reel
    assert "163" in REMEDIATION_SYNTHETIC              # la population mesuree
    assert "450" in REMEDIATION_SYNTHETIC              # le controle des mergees
    # La prescription par cause (dispatch) est explicitement ecartee.
    assert "pr-gate-rerun.yml" in REMEDIATION_SYNTHETIC
    # Le geste gratuit d'abord : close/reopen AVANT le push qui reset le DWELL.
    assert (REMEDIATION_SYNTHETIC.index("gh pr close N")
            < REMEDIATION_SYNTHETIC.index("commit-tree"))
    # Un [skip ci] de tete rend le close/reopen inerte : le texte le dit.
    assert "[skip ci]" in REMEDIATION_SYNTHETIC


def test_retarget_remedy_no_longer_presents_the_dispatch_as_the_catchup():
    # Mesure #30051 (2026-12-04) : le dispatch POSTe un verdict qui ne
    # satisfait pas le contexte requis. Le remede du retarget nomme le geste
    # qui debloque d'abord, et dit du dispatch ce qu'il fait reellement.
    remedy = REMEDIATION_RETARGET
    assert remedy.index("gh pr close N") < remedy.index("pr-gate-rerun.yml")
    assert "ne DEBLOQUE PAS" in remedy
    assert "pr-gate-synthetic" in remedy
    assert "Rattrapage automatique" not in remedy


def test_no_remediation_text_carries_a_backslash():
    # Un antislash dans un corps poste via `-f body=` est interprete a
    # l'ecriture (mesure 03/12 : `\b` publie en backspace). Les recettes
    # commit-tree s'ecrivent donc sans guillemets echappes.
    for text in (REMEDIATION_SYNTHETIC, REMEDIATION_RETARGET, REMEDIATION_BOT):
        assert "\\" not in text


def test_advisory_comments_are_not_nits_whatever_the_class():
    """Aucun des trois advisories ne doit devenir une reserve aux yeux de B.0.

    Sinon chaque PR signalee gagne un nit non leve et ne se merge plus jamais.
    Le temoin positif porte sur la MEME forme (marqueur + titre) : un
    `classify=None` d'instrument aveugle ne passe pas ce test.
    """
    import check_unaddressed_nits as b0

    def assembled(remediation, title, cause_line="Cause mesuree : base changed "
                                                 "at 2026-12-03T20:22:09Z"):
        return _comment_body(remediation, cause_line, title)

    for remediation, title in ((REMEDIATION_SYNTHETIC, COMMENT_TITLE_SYNTHETIC),
                               (REMEDIATION_RETARGET, COMMENT_TITLE_ABSENT),
                               (REMEDIATION_BOT, COMMENT_TITLE_ABSENT)):
        body = assembled(remediation, title)
        assert b0.classify("jsboige", body) is None, remediation[:40]
        assert b0._block_emitted(body) is False, remediation[:40]
    # temoins : la meme forme, un marqueur dans la prose -> reserve vivante.
    assert b0.classify("jsboige", assembled("CONCERNS: voir ci-dessous",
                                            COMMENT_TITLE_SYNTHETIC)) == "BOT-CONCERN"
    assert b0.classify("jsboige", assembled("a corriger avant merge",
                                            COMMENT_TITLE_SYNTHETIC)) == "BOT-CONCERN"


def _comment_body_of(remediation):
    return _comment_body(remediation, "Cause mesuree : base changed at "
                                      "2026-12-03T20:22:09Z")


def test_comment_is_stale_reads_the_live_body():
    bodies = {7: _comment_body_of(REMEDIATION_RETARGET)}

    def fake_gh_json(args):
        # La forme REELLE de l'endpoint : un objet portant `body`. Un faux qui
        # rendrait la chaîne nue lirait « perime = False » pour la mauvaise
        # raison (corps illisible), et le premier assert passerait a vide.
        assert args[0] == "api"
        return {"body": bodies[int(args[1].rsplit("/", 1)[1])], "id": 7}

    with mock.patch("pr_gate_missing._gh_json", fake_gh_json):
        # Meme texte : frais.
        assert comment_is_stale("jsboige/CoursIA", 7, REMEDIATION_RETARGET) is False
        # L'autre classe : perime.
        assert comment_is_stale("jsboige/CoursIA", 7, REMEDIATION_SYNTHETIC) is True
        # Un remede corrige par une mesure : perime aussi (le texte a change).
        assert comment_is_stale("jsboige/CoursIA", 7,
                                REMEDIATION_RETARGET + "\n- ligne corrigee") is True


def test_comment_is_stale_never_fires_on_an_unreadable_body():
    # Un echec de lecture n'est pas un « perime » : rien n'est reecrit.
    def boom(args):
        raise RuntimeError("gh failed (1): rate limit")
    with mock.patch("pr_gate_missing._gh_json", boom):
        assert comment_is_stale("jsboige/CoursIA", 7, REMEDIATION_SYNTHETIC) is False
    for raw in (None, {}, {"body": None}, {"body": ""}, [1, 2]):
        with mock.patch("pr_gate_missing._gh_json", lambda args, raw=raw: raw):
            assert comment_is_stale("jsboige/CoursIA", 7, REMEDIATION_SYNTHETIC) is False


def _run_main_with_existing_comment(row, extra, stale):
    """main() en mode apply AVEC un commentaire marque deja present.

    Retourne (posted, patched) : corps postes, corps reecrits.
    """
    posted, patched = [], []
    with mock.patch("pr_gate_missing.ensure_label", lambda *a, **k: None), \
         mock.patch("pr_gate_missing.list_open_prs", lambda repo: [row]), \
         mock.patch("pr_gate_missing.labeled_prs", lambda repo, label: {}), \
         mock.patch("pr_gate_missing.enrich_candidate", lambda repo, n: extra), \
         mock.patch("pr_gate_missing.existing_comment", lambda repo, n: 12345), \
         mock.patch("pr_gate_missing.comment_is_stale",
                lambda repo, cid, rem: stale), \
         mock.patch("pr_gate_missing.apply_label"), \
         mock.patch("pr_gate_missing.post_comment",
                side_effect=lambda repo, n, body, dry: posted.append(body)), \
         mock.patch("pr_gate_missing.retract_comment",
                side_effect=lambda repo, cid, body, dry: patched.append(body)), \
         mock.patch("pr_gate_missing._gh_write",
                    side_effect=lambda args, what: True):
        rc = main(["--repo", "jsboige/CoursIA"])
    assert rc == 0
    return posted, patched


def _posted_only_row(number=30051):
    return classify_input(number, "main", False, "jsboige",
                          _codeql_only_rollup() + [_posted_gate()])


def test_stale_absent_comment_is_rewritten_for_a_posted_gate():
    """Le chemin reel de #30051 : `missing` -> dispatch -> verdict POSTe.

    L'ancien commentaire disait « absent du rollup » et prescrivait le
    dispatch ; il est reecrit en place avec le remede de la classe.
    """
    row = _posted_only_row()
    extra = {"mergeable_state": "clean", "head_sha": "e" * 40,
             "head_subject": "Add(parite,#28212): attestation",
             "base_changed_at": "2026-12-03T20:22:09Z", "last_pr_run_at": None}
    posted, patched = _run_main_with_existing_comment(row, extra, stale=True)
    assert posted == []
    assert len(patched) == 1
    assert COMMENT_TITLE_SYNTHETIC in patched[0]
    assert REMEDIATION_SYNTHETIC in patched[0]
    assert COMMENT_TITLE_ABSENT not in patched[0]


def test_fresh_comment_is_left_alone():
    row = _posted_only_row()
    extra = {"mergeable_state": "clean", "head_sha": "e" * 40,
             "head_subject": "x", "base_changed_at": None, "last_pr_run_at": None}
    posted, patched = _run_main_with_existing_comment(row, extra, stale=False)
    assert posted == [] and patched == []


def test_existing_comment_returns_a_numeric_rest_id():
    # Mesure 2026-12-04 (#29552) : `gh pr view --json comments` rend un id de
    # noeud GraphQL, auquel issues/comments/{id} repond 404. Seul un id REST
    # numerique peut etre relu ou reecrit en place.
    calls = []
    holder = {}

    def fake_rows(args):
        calls.append(args)
        return holder["out"]

    for out, expected in (([7354453033], 7354453033), ([], None),
                          (["IC_kwDOH2Odns8AAAABtlwMKQ"], None),
                          ([11, 12], 11)):
        holder["out"] = out
        with mock.patch("pr_gate_missing._gh_rows", fake_rows):
            assert existing_comment("jsboige/CoursIA", 29552) == expected
    route = " ".join(calls[0])
    assert "issues/29552/comments" in route
    assert "pr view" not in route and COMMENT_MARKER_START in route
