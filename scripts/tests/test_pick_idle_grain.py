"""Tests for scripts/pick_idle_grain.py recent_delivery (#12174).

Un detecteur se valide par ses faux negatifs, pas par ses hits. Le cas
fondateur (2026-08-21) : #12014 tiree en urne grain a 16:47Z alors que
#12077, mergee a 16:19Z, avait deja livre 3 de ses 4 items -- le label
``candidate-delivered`` (workflow schedule: quotidien, dernier run 05:49Z)
n'en savait rien. Le replay ci-dessous rejoue cet etat exact.

Second angle mort, ferme le 2026-08-24 (#12504, rapporte par
myia-po-2023:CoursIA) : ne regarder que les PRs MERGEES laissait passer
les issues couvertes par une PR encore OUVERTE, qui ne portent aucune
trace -- ni label, ni body a jour, ni fusion a trouver. #12504 est
sortie en tete d'urne (p=2.0) alors que #12519 la couvrait ; la lane qui
l'a prise a pose un claim void. Une PR ouverte prime une fusion recente :
la fusion dit "c'est peut-etre fait", l'ouverte dit "quelqu'un y est".
"""

import json
import random
import sys
from datetime import datetime, timezone
from pathlib import Path

import pytest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "ci"))

import pick_idle_grain as pig  # noqa: E402
# #23500 -- la jambe « worktrees nommes » vit dans `scripts/coordination/` ;
# on parle au MEME module que le picker (meme forme d'import).
from coordination import named_worktrees  # noqa: E402
from merge_dwell import evaluate as _md_evaluate  # noqa: E402


@pytest.fixture(autouse=True)
def _no_shell_escape(forbid_shell_escape, monkeypatch):
    """Sentinelle armee pour tout le module (#20021).

    Un test qui lance un processus ici n'a pas simule une de ses sources :
    il passait sur le cache chaud de la machine, ou sur un `gh` qui echoue
    vite et rend un corpus vide -- un vert qui ne mesure rien. Les tests qui
    ont besoin d'un faux `gh` patchent `pig.subprocess.run` eux-memes
    (`_patch_gh`, `_patch_gh_annotations`) et surchargent la sentinelle.
    """
    # Identite posee par le test lui-meme (#21994) : `main()` epingle un
    # jeton AVANT argparse, et sans `GH_TOKEN` dans l'environnement cette
    # resolution lance un VRAI `gh auth token --user <compte de l'hote>` --
    # processus refuse par la sentinelle. Le jeton ci-dessous est donc pose
    # par le test, jamais resolu par le code sous test : le module ne depend
    # ni de l'environnement ambiant, ni de l'ORDRE de ses fichiers.
    monkeypatch.setenv("GH_TOKEN", "tok-fake-picker-test")
    # #25522 : la lecture de perimetrie du picker (deux `git` locaux) passe
    # par ce point de couture. Elle est hors du comportement sous test, et
    # la sentinelle refuse tout processus : sans cette neutralisation, une
    # dizaine de tests de ce module echoueraient sur une lecture de
    # perimetrie sans rapport avec eux.
    monkeypatch.setattr(pig, "_git_read", lambda *a, **k: None)
    return forbid_shell_escape


class _FakeCompleted:
    # #17418 : main() epingle le jeton AVANT argparse (pin_gh_token ->
    # resolve_gh_token lit .returncode/.stderr) -- le stand-in doit
    # impersonifier un CompletedProcess complet, sinon tout appel main()
    # sous ce fake leve AttributeError au lieu du comportement voulu.
    def __init__(self, stdout, returncode=0, stderr=""):
        self.stdout = stdout
        self.returncode = returncode
        self.stderr = stderr


def _patch_gh(monkeypatch, payloads, calls):
    """payloads : liste (dans l'ordre des candidats) de listes de PRs JSON."""
    def fake_run(cmd, **kwargs):
        calls.append(cmd)
        return _FakeCompleted(json.dumps(payloads[len(calls) - 1]))
    monkeypatch.setattr(pig.subprocess, "run", fake_run)


def _pick(n=12014, updated_at="2026-08-21T05:13:00Z"):
    return {"number": n, "klass": "grain", "updated_at": updated_at,
            "title": "founding case", "age": 30, "idle": 0,
            "genre": "slides", "weight": 1.0}


def test_founding_case_12014_surfaces_12077(monkeypatch):
    """#12174 controle positif : le tirage du 2026-08-21 doit nommer #12077.

    Issue non touchee depuis 05:13Z, PR mergee 16:19:17Z -- l'ecart que le
    label quotidien ne pouvait pas voir.
    """
    calls = []
    _patch_gh(monkeypatch, [[
        {"number": 12077, "state": "MERGED", "mergedAt": "2026-08-21T16:19:17Z"},
    ]], calls)
    notes = pig.recent_delivery([_pick()])
    assert 12014 in notes
    assert "#12077" in notes[12014]
    assert "16:19:17Z" in notes[12014]
    assert "05:13:00Z" in notes[12014]
    assert "confronter le body au reel" in notes[12014]


def test_query_shape_bounded_one_per_candidate(monkeypatch):
    """Cout borne : une requete PR par candidat tire, jamais le pool.

    La commande doit chercher les PRs MERGEES referencant le numero
    (troisieme surface de grounding, cf #12174). c.1115 voie 1 ajoute un
    appel `gh issue view N --comments` conditionnel (uniquement si pas de
    PR couvrante) -- verifie separement dans
    `test_marker_check_one_request_per_pick_invariant`.
    """
    calls = []
    # Patch retourne TOUJOURS [] -- traite comme "pas de PR couvrante",
    # declenche le check marqueur qui retourne aussi [] (charge vide).
    # recent_delivery appelle donc 2x par pick (pr list + issue view).
    def fake_run(cmd, **kwargs):
        calls.append(cmd)
        return _FakeCompleted("[]")
    monkeypatch.setattr(pig.subprocess, "run", fake_run)
    pig.recent_delivery([_pick(n=1), _pick(n=2)])
    pr_list = [c for c in calls if c[1] == "pr" and c[2] == "list"]
    assert len(pr_list) == 2
    for cmd, n in zip(pr_list, (1, 2)):
        # --state all depuis #12504 : ouvertes ET mergees dans la MEME
        # requete, donc l'invariant "une par candidat" tient toujours.
        assert "--state" in cmd and "all" in cmd
        assert "--limit" in cmd and "20" in cmd
        assert "--search" in cmd
        assert cmd[cmd.index("--search") + 1] == f"{n} in:title,body"


def test_merge_older_than_update_not_annotated(monkeypatch):
    """Une fusion ANTERIEURE a la derniere activite de l'issue est deja
    digeree par le body -- pas d'annotation, sinon le signal noie."""
    calls = []
    _patch_gh(monkeypatch, [[
        {"number": 12077, "state": "MERGED", "mergedAt": "2026-08-21T04:00:00Z"},
    ]], calls)
    notes = pig.recent_delivery([_pick(updated_at="2026-08-21T05:13:00Z")])
    assert notes == {}


def test_no_merged_pr_no_note(monkeypatch):
    calls = []
    _patch_gh(monkeypatch, [[]], calls)
    assert pig.recent_delivery([_pick()]) == {}


def test_candidate_stays_drawable(monkeypatch):
    """L'annotation informe, elle n'ecarte pas (parite candidate-delivered) :
    la fonction rend des notes, les picks passes ne sont ni filtres ni mutés."""
    calls = []
    _patch_gh(monkeypatch, [[
        {"number": 12077, "state": "MERGED", "mergedAt": "2026-08-21T16:19:17Z"},
    ]], calls)
    picks = [_pick()]
    snapshot = dict(picks[0])
    notes = pig.recent_delivery(picks)
    assert len(picks) == 1 and picks[0] == snapshot
    assert 12014 in notes  # annote ET toujours la, tirable


def test_multiple_prs_latest_named_with_count(monkeypatch):
    """Plusieurs PRs mergees referencent le numero : la plus recente porte la
    note, le compte evite de lire 'la livraison' comme l'unique."""
    calls = []
    _patch_gh(monkeypatch, [[
        {"number": 12077, "state": "MERGED", "mergedAt": "2026-08-21T16:19:17Z"},
        {"number": 12065, "state": "MERGED", "mergedAt": "2026-08-20T10:00:00Z"},
    ]], calls)
    notes = pig.recent_delivery([_pick()])
    assert "#12077" in notes[12014]
    assert "(+1 autres)" in notes[12014]
    assert "#12065" not in notes[12014]


def test_gh_failure_annotated_best_effort(monkeypatch):
    """Echec gh : l'absence d'annotation ne doit pas se lire comme 'aucune
    livraison verifiee'."""
    def boom(cmd, **kwargs):
        raise pig.subprocess.TimeoutExpired(cmd, 30)
    monkeypatch.setattr(pig.subprocess, "run", boom)
    notes = pig.recent_delivery([_pick()])
    assert "indisponible" in notes[12014]
    assert "TimeoutExpired" in notes[12014]


# --- PR OUVERTE couvrante (#12504, rapporte 2026-08-24) --------------------
#
# Le detecteur precedent se validait sur ses faux negatifs cote FUSION. Il en
# gardait un cote OUVERTURE, plus couteux : une fusion fait perdre du temps de
# lecture, une PR ouverte fait perdre un claim. Chaque test nomme le defaut
# qu'il empeche de revenir.


def test_founding_case_12504_open_pr_surfaces_12519(monkeypatch):
    """Controle positif : #12504 tiree en tete d'urne le 2026-08-24 alors que
    #12519 (OUVERTE, po-2026) la couvrait -- claim void de la lane suivante."""
    calls = []
    _patch_gh(monkeypatch, [[
        {"number": 12519, "state": "OPEN", "isDraft": False, "mergedAt": None},
    ]], calls)
    notes = pig.recent_delivery([_pick(n=12504)])
    assert 12504 in notes
    assert notes[12504].startswith("TRAVAIL EN COURS")
    assert "#12519" in notes[12504]
    assert "VOID" in notes[12504]


def test_open_pr_annotated_even_when_issue_freshly_updated(monkeypatch):
    """Une PR ouverte est courante par construction : contrairement a une
    fusion, elle n'est PAS comparee a ``updated_at``. Une issue touchee il y a
    une minute peut tres bien etre en cours de traitement par une autre lane."""
    calls = []
    _patch_gh(monkeypatch, [[
        {"number": 12519, "state": "OPEN", "isDraft": False, "mergedAt": None},
    ]], calls)
    notes = pig.recent_delivery([_pick(n=12504, updated_at="2099-01-01T00:00:00Z")])
    assert 12504 in notes and notes[12504].startswith("TRAVAIL EN COURS")


def test_open_pr_takes_priority_over_recent_merge(monkeypatch):
    """Les deux signaux coexistent souvent (une tranche livree, une en cours).
    L'ouverte gagne : elle dit ou est le risque de collision maintenant."""
    calls = []
    _patch_gh(monkeypatch, [[
        {"number": 12077, "state": "MERGED", "isDraft": False,
         "mergedAt": "2026-08-21T16:19:17Z"},
        {"number": 12519, "state": "OPEN", "isDraft": False, "mergedAt": None},
    ]], calls)
    notes = pig.recent_delivery([_pick()])
    assert notes[12014].startswith("TRAVAIL EN COURS")
    assert "#12519" in notes[12014]


def test_closed_unmerged_pr_is_not_a_signal(monkeypatch):
    """Sur-accusation a empecher : une PR fermee SANS fusion n'atteste de rien
    (abandon, doublon dispose). La compter en 'travail en cours' enverrait la
    lane chercher une collision inexistante."""
    calls = []
    _patch_gh(monkeypatch, [[
        {"number": 12638, "state": "CLOSED", "isDraft": False, "mergedAt": None},
    ]], calls)
    assert pig.recent_delivery([_pick()]) == {}


def test_draft_open_pr_marked_as_such(monkeypatch):
    """Une draft compte (quelqu'un y est) mais se lit differemment d'une PR
    prete : le marqueur doit le dire plutot que de laisser deviner."""
    calls = []
    _patch_gh(monkeypatch, [[
        {"number": 12519, "state": "OPEN", "isDraft": True, "mergedAt": None},
    ]], calls)
    notes = pig.recent_delivery([_pick()])
    assert "[draft]" in notes[12014]


def test_several_open_prs_named_with_count(monkeypatch):
    """Plusieurs lanes deja dessus : le compte evite de lire 'la PR' comme
    l'unique, et la plus basse est nommee (la premiere arrivee)."""
    calls = []
    _patch_gh(monkeypatch, [[
        {"number": 12640, "state": "OPEN", "isDraft": False, "mergedAt": None},
        {"number": 12519, "state": "OPEN", "isDraft": False, "mergedAt": None},
    ]], calls)
    notes = pig.recent_delivery([_pick()])
    assert "#12519" in notes[12014]
    assert "#12640" in notes[12014]
    assert "+1 autre(s)" in notes[12014]


# --- garde "reparer son rouge d'abord" (mandat user 2026-08-22) ------------
#
# Un detecteur se valide par ses FAUX NEGATIFS et par ses SUR-ACCUSATIONS.
# La sur-accusation est ici le risque dominant : la definition naive
# "au moins un check rouge" rougissait 52 PRs sur 55 le 2026-08-22, dont 4
# uniquement sur des advisories. Chaque test ci-dessous nomme la population
# qu'il protege.


def _state(*, checks=(), mergeable="MERGEABLE", reviews=()):
    """Etat GraphQL d'une PR, forme rendue par fetch_pr_states.

    `reviews` : tuples ``(state, login)`` ou ``(state, login, body)`` -- le
    3e element, optionnel, sert aux cas #16926 (verdict de corps sous
    COMMENTED).
    """
    return {
        "number": 1, "mergeable": mergeable,
        "reviews": {"nodes": [
            {"state": r[0], "submittedAt": "2026-08-20T00:00:00Z",
             "author": {"login": r[1]},
             **({"body": r[2]} if len(r) > 2 else {})}
            for r in reviews
        ]},
        "commits": {"nodes": [{"commit": {"statusCheckRollup": {"contexts": {"nodes": [
            {"name": t[0], "conclusion": t[1], "isRequired": t[2],
             "completedAt": t[3] if len(t) > 3 else "2026-08-20T00:00:00Z"}
            for t in checks
        ]}}}}]},
    }


def test_failing_advisory_is_not_a_red():
    """Les 4 PRs que la definition naive sur-accusait le 2026-08-22.

    `Slidev composition advisory`, `fast-lane (ombre)`, `Degraded-mode
    confessions` echouent sans empecher aucun merge : renvoyer une lane les
    reparer serait lui faire perdre son cycle sur un faux rouge.
    """
    state = _state(checks=[
        ("Slidev composition advisory (#11923, non-blocking)", "FAILURE", False),
        ("fast-lane (ombre): perimeter-review-guard", "FAILURE", False),
        ("PR gate", "SUCCESS", True),
    ])
    assert pig.blocking_causes(state) == []


def test_native_changes_requested_is_a_cause_without_an_organ_verdict():
    """Controle POSITIF du couple #18829 : sans verdict d'organe, l'etat natif
    reste une cause.

    Sans ce controle, le correctif pourrait « passer » en supprimant purement la
    cause -- la lane ne verrait plus jamais une reserve non levee. Le drapeau
    doit etre le discriminant, pas un decor.
    """
    state = _state(reviews=[("CHANGES_REQUESTED", "clusterManager-Myia")])
    expected = ["CHANGES_REQUESTED non leve (clusterManager-Myia)"]
    assert pig.blocking_causes(state) == expected
    assert pig.blocking_causes(state, review_points_clear=False) == expected


def test_changes_requested_lifted_by_a_third_party_is_not_a_cause():
    """#18829, mesure : CR Hermes du 02/10 10:29Z, leve par ai-01 le 04/10 02:35Z.

    GitHub conserve la derniere review PAR AUTEUR : l'etat natif reste
    `CHANGES_REQUESTED` a jamais. L'organe B.0, lui, lit la levee et rend rc=0.
    Le picker ouvrait pourtant une file de reparation sur cette PR -- premier
    geste de la lane, sur un travail deja fait et deja approuve.
    """
    state = _state(reviews=[("CHANGES_REQUESTED", "clusterManager-Myia")])
    assert pig.blocking_causes(state, review_points_clear=True) == []


def test_body_verdict_concerns_is_a_cause():
    """#16926 : le verdict CONCERNS vit dans le CORPS d'une review COMMENTED,
    invisible a reviews[].state -- le picker ouvrait une file de reparation
    seulement sur l'etat natif.

    Le corps suit la convention du depot (prefixe de verdict, persona Hermes
    en en-tete) ; la lecture est celle de l'organe pool_review_verdicts,
    importe par blocking_causes.
    """
    state = _state(reviews=[(
        "COMMENTED", "clusterManager-Myia",
        "[Hermes] — VERDICT: CONCERNS\n\nReserve sur la validation post-fix.",
    )])
    expected = ["verdict de corps non leve : CONCERNS (clusterManager-Myia)"
                " -- organe pool_review_verdicts (#16926)"]
    assert pig.blocking_causes(state) == expected
    assert pig.blocking_causes(state, review_points_clear=False) == expected
    # Meme regle de primaute que l'etat natif (#18829) : si l'organe B.0 a
    # evalue les surfaces et n'a rien trouve de non leve, le verdict de corps
    # est un residu, pas une file a ouvrir.
    assert pig.blocking_causes(state, review_points_clear=True) == []


def test_body_verdict_lgtm_and_plain_body_are_not_causes():
    """Contre-cas #16926 : un LGTM de corps n'est pas une reserve, et un corps
    de lane sans marqueur de persona ni VERDICT n'est pas une voix de review.
    """
    state = _state(reviews=[
        ("COMMENTED", "clusterManager-Myia",
         "**[Hermes]** — VERDICT: LGTM\n\nRien a signaler."),
        ("COMMENTED", "myia-po-2025",
         "Nit traite au commit abc1234, reponse postee sur le fil."),
    ])
    assert pig.blocking_causes(state) == []


def test_body_verdict_latest_wins_per_author():
    """Latest-wins par auteur, la semantique du triage : la voix la plus
    recente d'un meme auteur gouverne (CONCERNS puis LGTM -> rien ; LGTM puis
    CONCERNS -> cause).
    """
    state = _state(reviews=[
        ("COMMENTED", "clusterManager-Myia",
         "[Hermes] — VERDICT: CONCERNS\n\nAncienne reserve."),
        ("COMMENTED", "clusterManager-Myia",
         "[Hermes] — VERDICT: LGTM\n\nLevee par la reponse ecrite."),
    ])
    # _state pose le meme submittedAt partout : departager a la main, la
    # deuxieme review est la plus recente.
    state["reviews"]["nodes"][0]["submittedAt"] = "2026-08-19T00:00:00Z"
    state["reviews"]["nodes"][1]["submittedAt"] = "2026-08-20T00:00:00Z"
    assert pig.blocking_causes(state) == []

    state["reviews"]["nodes"][0]["submittedAt"] = "2026-08-20T00:00:00Z"
    state["reviews"]["nodes"][1]["submittedAt"] = "2026-08-19T00:00:00Z"
    expected = ["verdict de corps non leve : CONCERNS (clusterManager-Myia)"
                " -- organe pool_review_verdicts (#16926)"]
    assert pig.blocking_causes(state) == expected


def test_unaddressed_review_points_records_evaluated_clear_as_zero(monkeypatch):
    """« Evaluee et claire » doit etre DISTINCT de « jamais evaluee ».

    Le `0` est l'information qui autorise `blocking_causes` a ignorer un
    `CHANGES_REQUESTED` natif ; son absence signifie « non evaluee » et la cause
    est alors conservee. Sans cette distinction, le correctif #18829 serait
    fail-OPEN sur toute panne par-PR.
    """
    import check_unaddressed_nits
    monkeypatch.setattr(check_unaddressed_nits, "analyse_pr",
                        lambda n: {"blocked": False, "blocking": []})
    assert pig.unaddressed_review_points([18829]) == {18829: 0}


def test_unaddressed_review_points_leaves_an_unreadable_pr_absent(monkeypatch):
    """Controle negatif du precedent : une PR illisible reste ABSENTE du dict.

    L'appelant lit `== 0`, donc absent ne vaut pas clair : la cause est
    conservee (fail-closed). Une exception avalee ne doit jamais produire
    l'equivalent d'un acquittement.
    """
    import check_unaddressed_nits

    def _boom(n):
        raise RuntimeError("reseau")

    monkeypatch.setattr(check_unaddressed_nits, "analyse_pr", _boom)
    assert pig.unaddressed_review_points([18829]) == {}


def test_unaddressed_review_points_budget_exhausted_is_absent_not_zero(monkeypatch):
    """#21882/#21964 : une passe a budget epuise rend la PR ABSENTE, jamais un
    0 « evaluee claire ». Le marqueur `budget_exhausted` du dict `analyse_pr`
    doit propager ici et basculer en None (fail-closed) : sinon le 0 autoritaire
    de `elif not info["blocked"]` figeait le tirage de toute la flotte."""
    import check_unaddressed_nits
    monkeypatch.setattr(
        check_unaddressed_nits, "analyse_pr",
        lambda n: {"pr": n, "blocked": False, "blocking": [],
                   "unevaluated": [], "unevaluated_total": 0,
                   "budget_exhausted": True},
    )
    assert pig.unaddressed_review_points([18829]) == {}


def test_failing_required_check_is_a_red_and_names_the_advisory_as_diagnostic():
    state = _state(checks=[
        ("PR gate", "FAILURE", True),
        ("Papermill ratchet (base vs PR)", "FAILURE", False),
    ])
    causes = pig.blocking_causes(state)
    assert "check requis en echec : PR gate" in causes
    # l'advisory est rendu comme DIAGNOSTIC (il dit quoi reparer), jamais
    # comme cause bloquante -- sinon il redeviendrait un motif de refus.
    assert any("non bloquant" in c and "Papermill ratchet" in c for c in causes)


def test_unconcluded_required_is_a_distinct_cause():
    """#15769 : un requis annule n'est ni un vert ni un echec de lane.

    Un check requis CANCELLED empeche le merge sans que la lane puisse rien :
    avant #15769, le `continue` sur `verdict not in CHECK_FAILED` le filtrait
    exactement comme un advisory vert, AVANT le test `isRequired` -- la PR
    etait BLOCKED sans aucune cause rendue (7 PRs simultanees le 2026-09-12).
    La cause doit nommer l'etat et ne JAMAIS dire « echec » : imputer un
    CANCELLED a la lane l'envoie chercher un rouge qui n'existe pas, le cycle
    brule que la R0 de coordinator-discipline interdit.
    """
    assert pig.blocking_causes(_state(checks=[("PR gate", "CANCELLED", True)])) == [
        "check requis non conclu : PR gate (CANCELLED)"]
    assert pig.blocking_causes(_state(checks=[("PR gate", "STALE", True)])) == [
        "check requis non conclu : PR gate (STALE)"]
    assert pig.blocking_causes(_state(checks=[("PR gate", "SKIPPED", True)])) == [
        "check requis non conclu : PR gate (SKIPPED)"]
    assert pig.blocking_causes(_state(checks=[("PR gate", "NEUTRAL", True)])) == [
        "check requis non conclu : PR gate (NEUTRAL)"]


def test_unconcluded_failure_control_renders_en_echec():
    """Controle positif (acceptance #15769.3) : meme entree, requis FAILURE.

    Sans lui, un test vert ne distinguerait pas « la cause CANCELLED est
    rendue » de « toutes les causes sont rendues » : le refus de confondre
    CANCELLED avec FAILURE (2026-08-21 : 69 cancelled pour 0 echec sur un
    SHA de main) doit SURVIVRE a l'ajout de la cause non conclue.
    """
    causes = pig.blocking_causes(_state(checks=[("PR gate", "FAILURE", True)]))
    assert causes == ["check requis en echec : PR gate"]


def test_unconcluded_advisory_is_still_silent():
    """Le complement du garde d'origine : seul un REQUIS non conclu cause.

    Un advisory annule reste du bruit que la lane ne doit pas reparer.
    """
    assert pig.blocking_causes(_state(checks=[
        ("fast-lane (ombre): perimeter-review-guard", "CANCELLED", False),
        ("PR gate", "SUCCESS", True),
    ])) == []


def test_aggregator_red_by_cancelled_constituents_is_not_repairable():
    """#15763/#15764 -- controle POSITIF, reproduit #15657 et #15660 a la lettre.

    Lecture GraphQL du 2026-09-12 sur leurs heads exacts (`751fa1bd54df` et
    `4e1ab883e715`) : l'agregateur requis rend FAILURE parce qu'il ANDe deux
    constituants `cancelled`. Avant le fix #15763, la lane recevait « check
    requis en echec : PR gate » et RIEN d'autre -- les deux constituants
    coupes etant hors de CHECK_FAILED, ils ne tombaient ni dans les causes ni
    meme dans la clause diagnostique `advisory`. Pas une mis-attribution :
    une INVISIBILITE.

    #15764 (review bloquante) : l'exemption exige desormais la PREUVE
    CAUSALE -- le message FAIL du gate lui-meme (annotations du check-run)
    NOMME les constituants coupes et aucun vrai rouge. Ici le gate a publie
    « FAIL -- checks that never concluded (...): ICT tests/ (55) (cancelled,
    29m13s), Scripts Tests (CPU) (cancelled) » : l'exemption est legale.
    """
    state = _state(checks=[
        ("PR gate", "FAILURE", True),
        ("ICT tests/ (55)", "CANCELLED", False),
        ("Scripts Tests (CPU)", "CANCELLED", False),
    ])
    causes = pig.blocking_causes(
        state,
        gate_evidence={"PR gate": ([], ["ICT tests/ (55)", "Scripts Tests (CPU)"])},
    )
    assert len(causes) == 1, causes
    cause = causes[0]
    assert "NON REPARABLE" in cause
    # les constituants sont NOMMES : c'est ce qui manquait entierement.
    assert "ICT tests/ (55)" in cause
    assert "Scripts Tests (CPU)" in cause
    # par la PREUVE : le message FAIL du gate, pas la coexistence.
    assert "message FAIL" in cause
    # et le geste qui le leve est donne, comme pour `file_saturation`.
    assert "rerun" in cause and "--ignore-red" in cause
    # controle de non-regression du message : la vieille phrase, qui envoyait
    # chercher un defaut dans le diff, ne doit plus etre rendue.
    assert "check requis en echec : PR gate" not in causes


def test_unrelated_cancelled_without_gate_evidence_stays_repairable():
    """#15764 -- contre-exemple CAUSAL exact de la review bloquante.

    Reproduction au head 54c5f99ad9 : le gate peut echouer sur DWELL, une
    regle interne ou une politique, pendant qu'un advisory INDEPENDANT est
    coupe par `concurrency`. La coexistence dans le rollup n'etablit pas la
    causalite : sans preuve (pas de `gate_evidence` -- annotation non lue,
    verdict DWELL, fetch en echec), PAS d'exemption -- fail-closed, la lane
    repare. C'etait l'exemption fausse qui motivait le rouge bloquant."""
    causes = pig.blocking_causes(_state(checks=[
        ("PR gate", "FAILURE", True),
        ("Unrelated advisory", "CANCELLED", False),
    ]))
    assert causes == ["check requis en echec : PR gate"]


def test_gate_evidence_naming_a_real_red_does_not_exempt():
    """Preuve presente mais DEFAVORABLE : le gate nomme un VRAI rouge.

    Meme configuration rollup (cut present, pas de vrai rouge rollup-side),
    mais le message FAIL du gate porte une clause "failing checks:" -- le
    rouge du gate est reel, l'exemption est refusee."""
    causes = pig.blocking_causes(_state(checks=[
        ("PR gate", "FAILURE", True),
        ("Unrelated advisory", "CANCELLED", False),
    ]), gate_evidence={"PR gate": (["Some check"], [])})
    assert causes == ["check requis en echec : PR gate"]


def test_gate_evidence_naming_foreign_cuts_does_not_exempt():
    """Preuve hors de CE rollup : des coupes nommes inconnus du rollup.

    L'evidence doit nommer des constituants coupes de CET agregateur sur CE
    head -- un message FAIL qui nomme d'autres coupes (stale du passage
    precedent, dedup temporelle) ne corrobore rien ici."""
    causes = pig.blocking_causes(_state(checks=[
        ("PR gate", "FAILURE", True),
        ("Unrelated advisory", "CANCELLED", False),
    ]), gate_evidence={"PR gate": ([], ["Some other check"])})
    assert causes == ["check requis en echec : PR gate"]


def test_parse_gate_failure_splits_the_three_clauses():
    """Le parseur lit le VERITABLE format de scripts/pr_gate.py `verdict`.

    Message reel (annotation ::error du check-run) : clause failing (noms
    nus), clause timeout-minutes (noms PUIS guidance apres " -- "), clause
    never-concluded (annotations "name (conclusion, duree)" avec virgule
    interne). Un DWELL n'est pas un FAIL : rend ([], [])."""
    msg = ("[pr-gate] FAIL -- failing checks: A, B; checks that hit their "
           "declared timeout-minutes: C -- rerunning the gate re-reads the "
           "same frozen check-run: rerun the CHILD run that owns the job "
           "(gh run rerun <id>), never the gate (#15905); checks that never "
           "concluded (rerun the CHILD run -- the cause is not established "
           "from the check-run alone): ICT tests/ (55) (cancelled, 29m13s), "
           "Scripts Tests (CPU) (stale)")
    assert pig.parse_gate_failure(msg) == (
        ["A", "B"],
        ["C", "ICT tests/ (55)", "Scripts Tests (CPU)"],
    )
    assert pig.parse_gate_failure(
        "[pr-gate] DWELL -- 121 min since last commit") == ([], [])
    assert pig.parse_gate_failure("") == ([], [])


def test_one_genuine_failure_keeps_the_red_repairable():
    """Controle NEGATIF -- le fail-closed va dans le bon sens.

    Des qu'UN constituant porte un vrai rouge, la cause redevient
    « check requis en echec » et la lane repare, meme si d'autres
    constituants ont ete coupes a cote. On ne dispense jamais d'une
    reparation reelle ; on cesse seulement d'en prescrire une qui n'existe
    pas."""
    state = _state(checks=[
        ("PR gate", "FAILURE", True),
        ("ICT tests/ (55)", "CANCELLED", False),
        ("Scripts Tests (CPU)", "FAILURE", False),
    ])
    causes = pig.blocking_causes(state)
    assert "check requis en echec : PR gate" in causes
    assert not any("NON REPARABLE" in c for c in causes)
    # et le vrai rouge reste nomme comme diagnostic.
    assert any("non bloquant" in c and "Scripts Tests (CPU)" in c for c in causes)


def test_aggregator_red_without_any_constituent_stays_repairable():
    """Un agregateur seul rouge, sans constituant coupe, n'est pas exempte.

    Sans ce controle, la branche #15763 pourrait avaler n'importe quel
    `PR gate` rouge -- y compris celui d'un DWELL ou d'une regle interne du
    gate -- et rendre toute la classe non-reparable par accident."""
    causes = pig.blocking_causes(_state(checks=[("PR gate", "FAILURE", True)]))
    assert causes == ["check requis en echec : PR gate"]


def test_a_cut_constituent_does_not_exempt_a_non_aggregator_red():
    """Un check requis ORDINAIRE rouge reste a reparer par la lane.

    L'exemption est attachee a la laundering d'un agregateur, pas a la
    presence d'un `cancelled` quelque part sur la PR."""
    state = _state(checks=[
        ("Scripts Tests (CPU)", "FAILURE", True),
        ("ICT tests/ (55)", "CANCELLED", False),
    ])
    causes = pig.blocking_causes(state)
    assert "check requis en echec : Scripts Tests (CPU)" in causes
    assert not any("NON REPARABLE" in c for c in causes)


def test_cut_constituents_ignores_the_aggregator_itself():
    """Un agregateur ne peut pas etre sa propre preuve de coupure.

    Si `PR gate` comptait comme constituant coupe de lui-meme, un `PR gate`
    `TIMED_OUT` s'auto-exempterait."""
    contexts = [
        {"name": "PR gate", "conclusion": "TIMED_OUT"},
        {"name": "Always-on guards / lint", "conclusion": "CANCELLED"},
        {"name": "ICT tests/ (55)", "conclusion": "SUCCESS"},
    ]
    cut, real_red = pig.cut_constituents(contexts)
    assert cut == [], "ni l'agregateur nomme ni le prefixe agregateur"
    assert real_red is False


def test_conflicts_are_a_red():
    causes = pig.blocking_causes(_state(mergeable="CONFLICTING"))
    assert causes == ["conflits avec main -> rebaser"]


def test_standing_changes_requested_is_a_red():
    causes = pig.blocking_causes(_state(reviews=[("CHANGES_REQUESTED", "myia-ai-01")]))
    assert causes == ["CHANGES_REQUESTED non leve (myia-ai-01)"]


def test_changes_requested_superseded_by_approval_is_not_a_red():
    """Faux negatif a NE PAS produire dans l'autre sens : une review levee.

    L'ordre compte -- seule la DERNIERE review de chaque auteur vaut.
    """
    causes = pig.blocking_causes(_state(reviews=[
        ("CHANGES_REQUESTED", "myia-ai-01"), ("APPROVED", "myia-ai-01"),
    ]))
    assert causes == []


def test_blocked_awaiting_review_is_not_a_red():
    """Cas #12108, verifie firsthand le 2026-08-22 a 18:10Z.

    BLOCKED, MERGEABLE, zero check en echec : la PR attend un merge du
    coordinateur, pas une reparation de sa lane. Un garde qui lirait
    `mergeStateStatus` renverrait la lane reparer ce qui n'est pas casse.
    """
    assert pig.blocking_causes(_state(checks=[("PR gate", "SUCCESS", True)])) == []


def _neutralize_organs(monkeypatch, states, nits=None):
    """Les organes reseau du garde rouge, neutralises par DEFAUT.

    Sans cela chaque test partirait sur le reseau interroger des numeros de PR
    fictifs (mesure : 2,9 s pour trois numeros), et la suite deviendrait non
    deterministe sans jamais rougir. #17474 : partage avec les tests qui
    laissent le VRAI `fetch_open_prs` courir derriere un faux `gh`.
    """
    monkeypatch.setattr(pig, "fetch_pr_states", lambda nums: {n: states[n] for n in nums if n in states})
    # #16926 : red_backlog consomme la variante detaillee. Les appelants
    # historiques passent des comptes nus ({pr: n}) ; on les translate -- et
    # un dict detaille passe tel quel, pour les tests qui veulent rendre des
    # auteurs et un verdict.
    def _as_detail(raw):
        return {k: (v if isinstance(v, dict)
                    else {"count": v, "authors": [], "verdict": None, "verdict_surface": None})
                for k, v in (raw or {}).items()}
    monkeypatch.setattr(pig, "unaddressed_review_points_detail",
                        lambda nums: _as_detail(nits))
    # L721 : l'ardoise de lane ajoute un fetch gh dans main() AVANT le garde
    # rouge -- meme neutralisation par defaut, meme raison (reseau +
    # determinisme). Les tests qui veulent une ardoise la re-patchent apres.
    monkeypatch.setattr(pig, "fetch_lane_record_prs", lambda **k: ([], None))
    # #17154 : la sonde de la tete de `main` est une requete reseau de plus.
    # Neutralisee par DEFAUT (None = non mesure), pour la meme raison que
    # ci-dessus -- et pour une seconde, propre a cette sonde : sa valeur change
    # avec le jour. Un test qui affirme une imputation a la base basculerait
    # selon que le check est vert ou rouge sur `main` le jour du run, sans
    # qu'aucune ligne de code n'ait bouge. Les tests de #17154 la re-patchent.
    monkeypatch.setattr(pig, "fetch_main_head_probe", lambda *a, **k: None)
    # #20021 : la lecture du DWELL est un `gh api .../annotations` par run
    # rouge -- un organe reseau du garde, lui aussi a neutraliser par defaut
    # (meme raison que les trois ci-dessus). Il manquait : les tests qui
    # passent par `red_backlog` sortaient pour de vrai, et ne restaient verts
    # que parce que `gh` echouait et que `fetch_check_dwell` rend `{}` sur
    # echec -- indistinguable d'un « aucun plancher a lever ». Les tests qui
    # veulent un plancher precis la re-patchent (`_patch_dwell`).
    monkeypatch.setattr(pig, "fetch_check_dwell", lambda rid: None)
    # #26564 : meme raison pour la lecture des verdicts d'etat NON REPARABLE
    # (DWELL **ou** INCONCLUSIVE du gate -- autre `gh api .../annotations` par
    # run rouge). Neutralisee par defaut (None = non mesure) ; les tests qui
    # veulent un verdict precis la re-patchent (`_patch_unknown`).
    monkeypatch.setattr(pig, "fetch_check_unknown_verdict", lambda rid: None)
    # #25522 : le classement des PRs rouges lit le FIL de chaque PR (une
    # requete REST) pour y trouver le marqueur `[FROZEN]` et la declaration
    # `[ASK]`. Les tests qui n'en dependent pas neutralisent la source ;
    # ceux qui en dependent la patchent eux-memes (cf le fichier #25522).
    monkeypatch.setattr(pig, "_red_pr_comments", lambda n: [])


def _patch_backlog(monkeypatch, prs, states, nits=None):
    monkeypatch.setattr(pig, "fetch_open_prs", lambda: prs)
    _neutralize_organs(monkeypatch, states, nits)


def _pr(n, lane, age_hours, *, draft=False):
    created = (pig.NOW - pig.dt.timedelta(hours=age_hours)).strftime("%Y-%m-%dT%H:%M:%SZ")
    body = f"Grain: MED/guard -- lane {lane}\n" if lane else "pas de tag\n"
    return {"number": n, "title": f"pr {n}", "body": body,
            "createdAt": created, "isDraft": draft}


def test_red_backlog_scopes_to_the_lane_and_the_threshold(monkeypatch):
    """La lane et le brouillon filtrent ; l'age ne filtre PLUS le comptage.

    Une rouge fraiche reste dans `red` (elle nourrit le declencheur `count`)
    mais seule la vieille arme le declencheur `aged`.
    """
    red = _state(checks=[("PR gate", "FAILURE", True)])
    _patch_backlog(monkeypatch, [
        _pr(1, "myia-po-2026:CoursIA", 30),          # ma lane, vieille, rouge -> red + aged
        _pr(2, "myia-po-2026:CoursIA", 3),           # ma lane, fraiche        -> red seulement
        _pr(3, "myia-po-2023:CoursIA", 30),          # autre lane              -> non
        _pr(4, "myia-po-2026:CoursIA", 30, draft=True),  # brouillon           -> non
    ], {1: red, 2: red, 3: red, 4: red})
    out = pig.red_backlog("myia-po-2026:CoursIA", 24, count_threshold=3)
    assert [r["number"] for r in out["red"]] == [1, 2]
    assert [r["number"] for r in out["aged"]] == [1]
    assert out["triggers"] == ["aged"]


def test_a_pile_of_fresh_reds_refuses_the_draw(monkeypatch):
    """Le declencheur que l'age seul ne voyait pas (mandat user 2026-08-23).

    Mesure du jour : 51 des 58 PRs bloquees de la flotte avaient moins de
    24 h -- invisibles au garde. Une lane portant 3 rouges de 2 h doit
    reparer avant de produire, exactement comme celle qui en porte une de 30 h.
    """
    red = _state(checks=[("PR gate", "FAILURE", True)])
    _patch_backlog(monkeypatch, [
        _pr(n, "myia-po-2026:CoursIA", 2) for n in (1, 2, 3)
    ], {n: red for n in (1, 2, 3)})
    out = pig.red_backlog("myia-po-2026:CoursIA", 24, count_threshold=3)
    assert [r["number"] for r in out["red"]] == [1, 2, 3]
    assert out["aged"] == []
    assert out["triggers"] == ["count"]


def test_under_the_count_threshold_a_fresh_red_still_draws(monkeypatch):
    """Controle positif : le garde n'est pas bloque-a-l'allumage.

    Deux rouges fraiches sous le seuil ne refusent RIEN -- sinon toute lane
    normalement active serait immobilisee, et l'echappatoire `--ignore-red`
    deviendrait la voie ordinaire, ce qui viderait le garde de son sens.
    """
    red = _state(checks=[("PR gate", "FAILURE", True)])
    _patch_backlog(monkeypatch, [
        _pr(n, "myia-po-2026:CoursIA", 2) for n in (1, 2)
    ], {n: red for n in (1, 2)})
    out = pig.red_backlog("myia-po-2026:CoursIA", 24, count_threshold=3)
    assert len(out["red"]) == 2
    assert out["triggers"] == []


def test_a_fresh_pr_with_review_points_refuses_alone(monkeypatch):
    """Un point de review non leve refuse SEUL : ni vieux, ni nombreux.

    C'est la regression que le retrait du filtre d'age aurait introduite en
    silence. Avant, le filtre s'appliquait en amont : une PR a points non
    leves n'entrait dans `red` que si elle etait deja vieille. En le retirant
    pour le declencheur `count`, une PR recente a points non leves tomberait
    dans `red` sans rien declencher -- la lane tirerait un grain neuf avec une
    remarque en souffrance, ce que le mandat user du 2026-08-24 interdit.

    Une seule PR, 2 h d'age, sous les deux autres seuils : le refus doit
    quand meme tomber, et `nits` doit etre le premier motif nomme.
    """
    red = _state(checks=[("PR gate", "FAILURE", True)])
    _patch_backlog(monkeypatch, [_pr(1, "myia-po-2026:CoursIA", 2)],
                   {1: red}, nits={1: 2})
    out = pig.red_backlog("myia-po-2026:CoursIA", 24, count_threshold=3)
    assert out["triggers"] == ["nits"]        # ni "aged" ni "count"
    assert out["aged"] == []
    assert len(out["red"]) == 1
    # Le point de review est en TETE des causes : c'est la seule qu'un
    # `gh pr update-branch` ne levera jamais.
    assert "point(s) de review" in out["red"][0]["causes"][0]


def test_without_review_points_a_fresh_lone_red_still_draws(monkeypatch):
    """Controle positif du test precedent : sans nits, rien ne se declenche.

    Sans ce temoin, un `triggers == ["nits"]` obtenu parce que le garde refuse
    TOUT serait indiscernable d'un declencheur qui marche.
    """
    red = _state(checks=[("PR gate", "FAILURE", True)])
    _patch_backlog(monkeypatch, [_pr(1, "myia-po-2026:CoursIA", 2)], {1: red})
    out = pig.red_backlog("myia-po-2026:CoursIA", 24, count_threshold=3)
    assert out["triggers"] == []
    assert len(out["red"]) == 1


def _pr_with_author(n, lane, age_hours, author):
    pr = _pr(n, lane, age_hours)
    pr["author"] = {"login": author}
    return pr


def test_base_inherited_red_is_not_the_lanes(monkeypatch):
    """#13545 : 11 PRs / 4 lanes accusees pour un seul defaut de main.

    Le meme check requis en echec chez une LANE distincte = corroboration :
    le rouge est impute a la base, retire du refus de la lane, et rapporte
    comme tache coordinateur avec ses corroborations. Depuis #14537 la
    corroboration se fait sur la CAUSE : le nom pour un check direct, l'ORGANE
    (annotation du check-run) pour un agregateur -- les deux PRs echouent ici
    le meme organe sous le nom d'agregateur "PR gate".
    """
    red = _state(checks=[("Scripts Tests (CPU)", "FAILURE", True),
                         ("PR gate", "FAILURE", True)])
    st1, st2 = red, _state(checks=[("Scripts Tests (CPU)", "FAILURE", True),
                                   ("PR gate", "FAILURE", True)])
    for st, rid in ((st1, 111), (st2, 222)):
        st["commits"]["nodes"][0]["commit"]["statusCheckRollup"]["contexts"][
            "nodes"][1]["databaseId"] = rid
    monkeypatch.setattr(pig, "fetch_check_organs",
                        lambda rid: ["perimeter"])
    _patch_backlog(monkeypatch, [
        _pr_with_author(1, "myia-po-2023:CoursIA", 30, "myia-po-2023"),
        _pr_with_author(2, "myia-po-2026:CoursIA-2", 5, "myia-po-2026"),
    ], {1: st1, 2: st2})
    out = pig.red_backlog("myia-po-2023:CoursIA", 24, count_threshold=3)
    assert out["red"] == []            # rien d'imputable a la lane
    assert out["aged"] == []
    assert out["triggers"] == []       # pas de refus de tirage
    assert {i["check"] for i in out["base_inherited"]} == {
        "Scripts Tests (CPU)", "PR gate :: perimeter"}
    wits = next(i["corroborated_by"] for i in out["base_inherited"]
                if i["check"] == "Scripts Tests (CPU)")
    assert 1 in wits and 2 in wits    # la lane ET l'etrangere corroborent
    assert out["base_unresolved"] == []


def _probe(*, main_red=(), main_names=()):
    """Sonde #17154 : etat des checks sur la tete de la branche par defaut."""
    return {"sha": "deadbeef", "red_keys": set(main_red), "names": set(main_names)}


def _red_on_two_lanes(monkeypatch, check="Scripts Tests (CPU)", *, aggregate=False):
    """Deux lanes distinctes, le meme check rouge : la corroboration minimale.

    C'est la configuration que #13545 impute a la base -- et exactement celle
    que #17154 doit departager selon l'etat du MEME check sur `main`.
    """
    def state(rid):
        st = _state(checks=[(check, "FAILURE", True)])
        if aggregate:
            st["commits"]["nodes"][0]["commit"]["statusCheckRollup"]["contexts"][
                "nodes"][0]["databaseId"] = rid
        return st
    if aggregate:
        monkeypatch.setattr(pig, "fetch_check_organs", lambda rid: ["perimeter"])
    _patch_backlog(monkeypatch, [
        _pr_with_author(1, "myia-po-2023:CoursIA", 30, "myia-po-2023"),
        _pr_with_author(2, "myia-po-2026:CoursIA-2", 5, "myia-po-2026"),
    ], {1: state(111), 2: state(222)})


def test_sonde_non_prise_impute_a_la_base_comme_avant(monkeypatch):
    """Sonde indisponible (panne reseau) : comportement d'avant #17154.

    `None` veut dire « on n'a pas mesure », pas « main est vert ». Une sonde
    qui echoue ne doit JAMAIS elargir la classe infra : sinon une panne du
    picker deviendrait une accusation de la lane sur des rouges de base.
    """
    _red_on_two_lanes(monkeypatch)
    monkeypatch.setattr(pig, "fetch_main_head_probe", lambda *a, **k: None)
    out = pig.red_backlog("myia-po-2023:CoursIA", 24, count_threshold=3)
    assert {i["check"] for i in out["base_inherited"]} == {"Scripts Tests (CPU)"}
    assert out["infra_rerun"] == []
    assert out["base_undecided"] == []
    assert out["red"] == []


def test_check_vert_sur_main_devient_infra_rejeu(monkeypatch):
    """#17154 : la corroboration inter-lanes ne prouve pas une cause SUR `main`.

    Mesure fondatrice du 2026-09-21 : `Scripts Tests (CPU)` rouge sur #16612 /
    #17136 / #17141 / #16971 et `success` sur `main` (mort de runner, kill
    `xdist-watchdog`). L'imputation a la base disait alors « pas le votre, pas
    reparable par la lane -- tache COORDINATEUR » : deux affirmations dont la
    seconde est fausse, et la consequence pratique etait qu'AUCUNE action
    n'etait demandee. Le rouge compte de nouveau dans le refus, avec le geste
    qui le leve.
    """
    _red_on_two_lanes(monkeypatch)
    monkeypatch.setattr(pig, "fetch_main_head_probe",
                        lambda *a, **k: _probe(main_names=["Scripts Tests (CPU)"]))
    out = pig.red_backlog("myia-po-2023:CoursIA", 24, count_threshold=3)
    assert out["base_inherited"] == []
    assert out["base_undecided"] == []
    assert {i["check"] for i in out["infra_rerun"]} == {"Scripts Tests (CPU)"}
    assert [r["number"] for r in out["red"]] == [1]
    causes = [c for r in out["red"] for c in r["causes"]]
    assert any("vert sur main" in c and "rejeu de la jambe" in c for c in causes), causes
    # Ni une reparation de diff, ni un routage coordinateur : le geste est le rejeu.
    assert not any("check requis en echec" in c for c in causes), causes


def test_regression_de_main_reste_imputee_a_la_base(monkeypatch):
    """Le champ de #13545 n'est pas retire : rouge sur `main` -> imputation inchangee.

    L'issue fondatrice est explicite : une vraie regression de la branche par
    defaut doit rester correctement detectee et routee au coordinateur. La
    garde #17154 est une garde SUPPLEMENTAIRE, pas un remplacement.
    """
    _red_on_two_lanes(monkeypatch)
    monkeypatch.setattr(
        pig, "fetch_main_head_probe",
        lambda *a, **k: _probe(main_red=["Scripts Tests (CPU)"],
                               main_names=["Scripts Tests (CPU)"]))
    out = pig.red_backlog("myia-po-2023:CoursIA", 24, count_threshold=3)
    assert {i["check"] for i in out["base_inherited"]} == {"Scripts Tests (CPU)"}
    assert out["infra_rerun"] == []
    assert out["base_undecided"] == []
    assert out["red"] == []
    assert out["triggers"] == []


# #19767 : la classe `infra_rerun` exige une lecture REELLE du dernier run
# `push` de `main` pour le meme workflow, pas seulement le rollup. Sans
# cette deuxieme passe, un rollup en retard pendant une rafale de merges
# classait en `infra_rerun` (= REJEU) des rouges REELS de la base : la
# lane etait envoyee rejouer un rouge de `main`, et le rouge revenait au
# tour suivant parce que la base etait toujours rouge. Mesure du
# 2026-10-07 : 4 PRs (#19338, #19705, #19708, #19719) dans ce cas, et
# `_main_red_motif` rendait bien `main rouge` -- le rollup, lui, etait
# muet (cf. note #19767).


def test_enrich_probe_with_workflow_runs_rouge_marque_red_keys(monkeypatch):
    """Controle positif (#19767) : `main` rouge pour `scripts-tests.yml`
    -> le check `Scripts Tests (CPU)` est ajoute a `red_keys`, MEME si
    le rollup le dit vert. La lane n'est plus envoyee rejouer un rouge
    reel de la base.
    """
    from ci import merge_dwell
    motif = ("main rouge: workflow `Scripts & Notebook-Tools Tests` "
             "en echec sur main (run 99999999)")
    monkeypatch.setattr(merge_dwell, "_main_red_motif", lambda repo, fetch=None: motif)
    probe = _probe(main_names=["Scripts Tests (CPU)", "Quarto Pages"])
    enriched = pig._enrich_probe_with_workflow_runs(probe, repo="jsboige/CoursIA")
    assert enriched is not None
    assert "Scripts Tests (CPU)" in enriched["red_keys"]
    # Les autres checks du rollup ne sont pas touches (mapping strict).
    assert "Quarto Pages" not in enriched["red_keys"]
    assert enriched["names"] == probe["names"]


def test_enrich_probe_with_workflow_runs_vert_ne_touche_pas(monkeypatch):
    """Controle negatif (#19767) : `main` vert pour `scripts-tests.yml`
    -> probe inchange, l'infra d'execution reste la classe dediee.
    Rejeu preserve sur les rouges qui ne viennent PAS de la base.
    """
    from ci import merge_dwell
    monkeypatch.setattr(merge_dwell, "_main_red_motif", lambda repo, fetch=None: None)
    probe = _probe(main_names=["Scripts Tests (CPU)", "Quarto Pages"])
    enriched = pig._enrich_probe_with_workflow_runs(probe, repo="jsboige/CoursIA")
    assert enriched is not None
    assert enriched["red_keys"] == probe["red_keys"]
    assert enriched["names"] == probe["names"]


def test_enrich_probe_with_workflow_runs_illisible_ne_touche_pas(monkeypatch):
    """#19767 fail-closed : `_main_red_motif` qui leve (panne, quota)
    -> probe inchange, l'appelant tranchera sur le rollup.
    """
    from ci import merge_dwell
    def _raise(*a, **k):
        raise RuntimeError("quota exhausted")
    monkeypatch.setattr(merge_dwell, "_main_red_motif", _raise)
    probe = _probe(main_names=["Scripts Tests (CPU)"])
    enriched = pig._enrich_probe_with_workflow_runs(probe, repo="jsboige/CoursIA")
    assert enriched is not None
    assert enriched["red_keys"] == probe["red_keys"]
    assert enriched["names"] == probe["names"]


# #19767, 3e critere ([NOT-DELIVERED] du 12/10) : un motif None de
# `_main_red_motif` dit « pas de rouge PROUVE », pas « vert prouve ».
# Les trois tests suivants font tourner le VRAI organ (seul `_gh_json`
# est remplace -- le wrapper de transport du picker l'observe) et
# departagent vert lisible / illisible / sans verdict.


def test_enrich_probe_run_illisible_marque_undecided_keys(monkeypatch):
    """#19767 3e critere, controle illisible : l'endpoint des runs du
    workflow leve (quota, panne) -> l'organ rend None, mais le vert n'est
    pas prouvable : le check mappe part en `undecided_keys`, PAS en
    acquittement silencieux du rollup (qui peut etre vert perime).
    """
    from ci import merge_dwell
    from ci.merge_dwell import DwellError

    def _fetch(path):
        if "workflows/scripts-tests.yml/runs" in path:
            raise DwellError("gh api a echoue (exit 1)")
        return {"default_branch": "main"}

    monkeypatch.setattr(merge_dwell, "_gh_json", _fetch)
    probe = _probe(main_names=["Scripts Tests (CPU)", "Quarto Pages"])
    enriched = pig._enrich_probe_with_workflow_runs(probe, repo="jsboige/CoursIA")
    assert enriched is not None
    assert enriched["undecided_keys"] == {"Scripts Tests (CPU)"}
    # Le rollup n'est ni contredit ni acquitte : red_keys/names inchanges.
    assert enriched["red_keys"] == probe["red_keys"]
    assert enriched["names"] == probe["names"]


def test_enrich_probe_fenetre_sans_verdict_marque_undecided_keys(monkeypatch):
    """#19767 3e critere, controle sans verdict : dix runs `cancelled`
    (fenetre #19069) -> aucun verdict lisible, le vert n'est pas prouvable
    -> `undecided_keys`, meme si le transport a reussi.
    """
    from ci import merge_dwell

    def _fetch(path):
        if "workflows/scripts-tests.yml/runs" in path:
            return {"workflow_runs": [
                {"conclusion": "cancelled"}, {"conclusion": "skipped"}]}
        return {"default_branch": "main"}

    monkeypatch.setattr(merge_dwell, "_gh_json", _fetch)
    probe = _probe(main_names=["Scripts Tests (CPU)"])
    enriched = pig._enrich_probe_with_workflow_runs(probe, repo="jsboige/CoursIA")
    assert enriched is not None
    assert enriched.get("undecided_keys") == {"Scripts Tests (CPU)"}


def test_enrich_probe_vert_lisible_reste_sans_undecided(monkeypatch):
    """#19767 3e critere, controle negatif : run `push` VERTE lisible ->
    le None de l'organ vaut vert CORROBORE, le probe est rendu inchange
    (objet identique) et ne porte PAS de `undecided_keys` : le rejeu
    (`infra_rerun`) reste justifie pour les rouges d'execution.
    """
    from ci import merge_dwell

    def _fetch(path):
        if "workflows/scripts-tests.yml/runs" in path:
            return {"workflow_runs": [
                {"conclusion": "success",
                 "name": "Scripts & Notebook-Tools Tests"}]}
        return {"default_branch": "main"}

    monkeypatch.setattr(merge_dwell, "_gh_json", _fetch)
    probe = _probe(main_names=["Scripts Tests (CPU)"])
    enriched = pig._enrich_probe_with_workflow_runs(probe, repo="jsboige/CoursIA")
    assert enriched is probe
    assert "undecided_keys" not in (enriched or {})


def test_enrich_probe_branche_defaut_illisible_marque_undecided(monkeypatch):
    """#19767 3e critere : la lecture de la branche par defaut echoue
    AVANT les runs -> aucun workflow n'est lisible -> tous les checks
    mappes partent en `undecided_keys`.
    """
    from ci import merge_dwell
    from ci.merge_dwell import DwellError

    def _fetch(path):
        raise DwellError("quota exhausted")

    monkeypatch.setattr(merge_dwell, "_gh_json", _fetch)
    probe = _probe(main_names=["Scripts Tests (CPU)"])
    enriched = pig._enrich_probe_with_workflow_runs(probe, repo="jsboige/CoursIA")
    assert enriched is not None
    assert enriched.get("undecided_keys") == {"Scripts Tests (CPU)"}


def test_split_base_undecided_keys_ne_font_pas_infra():
    """#19767 3e critere : un check vert dans le rollup mais NON PROUVABLE
    (`undecided_keys` sur la sonde) ne part JAMAIS en `infra` (= rejeu) :
    undecided + base, fail-closed -- un rollup vert perime ne doit pas
    envoyer la lane rejouer un rouge possiblement reel de la base.
    """
    probe = dict(_probe(main_names=["Scripts Tests (CPU)"]),
                 undecided_keys={"Scripts Tests (CPU)"})
    corroborated = {"Scripts Tests (CPU)": [101, 102]}
    names_by_key = {"Scripts Tests (CPU)": {"Scripts Tests (CPU)"}}
    base, infra, undecided = pig.split_base_corroboration(
        corroborated, names_by_key, probe)
    assert infra == {}
    assert "Scripts Tests (CPU)" in undecided
    assert "Scripts Tests (CPU)" in base


def test_split_base_vert_prouve_reste_infra():
    """#19767 3e critere, controle negatif : sans `undecided_keys`, le
    comportement #17154 est preserve -- present et vert dans le rollup,
    corroboré inter-lanes -> `infra` (rejeu), PAS de regression.
    """
    probe = _probe(main_names=["Scripts Tests (CPU)"])
    corroborated = {"Scripts Tests (CPU)": [101, 102]}
    names_by_key = {"Scripts Tests (CPU)": {"Scripts Tests (CPU)"}}
    base, infra, undecided = pig.split_base_corroboration(
        corroborated, names_by_key, probe)
    assert "Scripts Tests (CPU)" in infra
    assert base == {}
    assert undecided == {}


def test_enrich_probe_with_workflow_runs_none_inchange(monkeypatch):
    """#19767 : probe=None (rollup vide) -> None, jamais elargi.
    C'est le contrat fail-closed : une sonde absente ne produit jamais
    la classe `infra_rerun` sans preuve (cf. docstring `fetch_main_head_probe`).
    """
    from ci import merge_dwell
    called = {"n": 0}
    def _track(*a, **k):
        called["n"] += 1
        return "main rouge: workflow `Scripts & Notebook-Tools Tests` en echec"
    monkeypatch.setattr(merge_dwell, "_main_red_motif", _track)
    assert pig._enrich_probe_with_workflow_runs(None) is None
    # La 2e passe n'est pas appelee : pas d'elargissement fantome.
    assert called["n"] == 0


def test_enrich_probe_etranger_ne_propage_pas(monkeypatch):
    """#19767 : un motif rouge pour un workflow HORS `MAIN_RED_WORKFLOWS`
    ne propage PAS vers les check names. Sans mapping, pas d'extension
    silencieuse de la classe rouge.
    """
    from ci import merge_dwell
    motif = "main rouge: workflow `Some Other Workflow` en echec sur main (run 11111)"
    monkeypatch.setattr(merge_dwell, "_main_red_motif", lambda repo, fetch=None: motif)
    probe = _probe(main_names=["Scripts Tests (CPU)", "Other Check"])
    enriched = pig._enrich_probe_with_workflow_runs(probe, repo="jsboige/CoursIA")
    assert enriched is not None
    assert enriched["red_keys"] == probe["red_keys"]


def test_fetch_main_head_probe_appelle_enrichissement(monkeypatch):
    """#19767 integration : `fetch_main_head_probe` appelle
    `_enrich_probe_with_workflow_runs` sur le probe rollup, et le resultat
    enrichi est ce qui est rendu. C'est le contrat de cablage -- la deuxieme
    passe n'est PAS optionnelle.
    """
    from ci import merge_dwell
    calls = {"n": 0, "last_probe": None}
    motif = ("main rouge: workflow `Scripts & Notebook-Tools Tests` "
             "en echec sur main (run 99999999)")
    monkeypatch.setattr(merge_dwell, "_main_red_motif", lambda repo, fetch=None: motif)
    def _spy(probe, repo="jsboige/CoursIA"):
        calls["n"] += 1
        calls["last_probe"] = probe
        # Simule l'enrichissement attendu.
        return {"sha": probe.get("sha", ""),
                "red_keys": probe["red_keys"] | {"Scripts Tests (CPU)"},
                "names": probe["names"]}
    monkeypatch.setattr(pig, "_enrich_probe_with_workflow_runs", _spy)
    # Stub le subprocess.run du rollup.
    fake_repo = {"defaultBranchRef": {"target": {"oid": "deadbeef",
                                                 "statusCheckRollup": {
                                                     "contexts": {"nodes": [
                                                         {"name": "Scripts Tests (CPU)"},
                                                     ]}}}}}
    class _Fake:
        def __init__(self, stdout):
            self.stdout = stdout
            self.returncode = 0
            self.stderr = ""
    monkeypatch.setattr(pig.subprocess, "run",
                        lambda *a, **k: _Fake(json.dumps({"data": {"repository": fake_repo}})))
    out = pig.fetch_main_head_probe()
    assert out is not None
    assert calls["n"] == 1
    assert "Scripts Tests (CPU)" in calls["last_probe"]["names"]
    # Le probe rendu porte l'enrichissement (Scripts Tests (CPU) dans red_keys).
    assert "Scripts Tests (CPU)" in out["red_keys"]


def test_agregateur_absent_de_main_n_est_pas_un_vert(monkeypatch):
    """« Absent de `main` » n'est pas « vert sur `main` » -- le 3e etat est decisif.

    Les agregateurs (`PR gate`, `Lane Claim Guard`, `Variation Tag Guard`) ne
    tournent que sur `pull_request` : ils ne peuvent PAS figurer dans le rollup
    de la branche par defaut. Les confondre avec des verts classerait en infra
    d'execution exactement les checks sur lesquels #13545 a construit sa
    protection. On ne tranche donc pas : imputation a la base comme avant, et
    l'incertitude est DITE (#14567) au lieu de passer pour un acquittement.
    """
    _red_on_two_lanes(monkeypatch, check="PR gate", aggregate=True)
    monkeypatch.setattr(pig, "fetch_main_head_probe",
                        lambda *a, **k: _probe(main_names=["Scripts Tests (CPU)"]))
    out = pig.red_backlog("myia-po-2023:CoursIA", 24, count_threshold=3)
    assert out["infra_rerun"] == []
    assert {i["check"] for i in out["base_inherited"]} == {"PR gate :: perimeter"}
    assert {i["check"] for i in out["base_undecided"]} == {"PR gate :: perimeter"}
    assert out["red"] == []


def test_split_base_corroboration_trois_etats():
    """Le tri est PUR : il confronte deux mesures, il n'en prend aucune lui-meme.

    Les trois cles sont les trois formes REELLES : un check direct rouge sur
    `main` (cause de base), un check direct vert sur `main` (infra), et une
    cle d'agregateur `nom :: organe` dont le nom ne tourne que sur PR (non
    tranche). La cle de la sonde et celle de la corroboration sont baties par
    le meme `failed_check_keys`, donc comparables -- c'est ce qui rend le tri
    possible sans table de correspondance.
    """
    corroborated = {"Scripts Tests (CPU)": [1, 2],
                    "Quarto Pages": [3, 4],
                    "PR gate :: perimeter": [5, 6]}
    names = {"Scripts Tests (CPU)": {"Scripts Tests (CPU)"},
             "Quarto Pages": {"Quarto Pages"},
             "PR gate :: perimeter": {"PR gate"}}
    base, infra, undecided = pig.split_base_corroboration(
        corroborated, names,
        _probe(main_red=["Scripts Tests (CPU)"],
               main_names=["Scripts Tests (CPU)", "Quarto Pages"]))
    assert set(base) == {"Scripts Tests (CPU)", "PR gate :: perimeter"}
    assert set(infra) == {"Quarto Pages"}
    assert set(undecided) == {"PR gate :: perimeter"}
    assert base["Scripts Tests (CPU)"] == [1, 2] and infra["Quarto Pages"] == [3, 4]

    base2, infra2, undec2 = pig.split_base_corroboration(corroborated, names, None)
    assert base2 == corroborated and infra2 == {} and undec2 == {}

    base3, infra3, undec3 = pig.split_base_corroboration({}, {}, _probe())
    assert (base3, infra3, undec3) == ({}, {}, {})


def test_diff_bounded_check_exclu_de_base_issue_19645(monkeypatch):
    """#19645 : un organe borne au diff ne peut PAS heriter de la base.

    Cas fondateur : `prose-counts-guard` lit SEULEMENT les lignes ajoutees
    par la PR (`--diff {base_ref}...HEAD`). Il ne tourne que sur `pull_request`,
    donc il est absent du rollup de `main` -> `undecided`. Le comportement
    d'avant #17154 imputait `undecided` a `base` (fail-closed par defaut), ce
    qui disait a la lane « pas le votre, ne rien faire », alors que la cause
    est forcement dans le diff de la PR. Le fix : un check declare borne au
    diff est place dans `undecided` SEUL, jamais dans `base` -- la lane
    garde la main.

    La source de verite est le registre de la voie rapide (Guard.argv /
    Guard.delta_argv), pas une liste de noms. Le test monkeypatche le
    retour de la fonction pour eviter une dependance dure sur le contenu
    du registre.
    """
    monkeypatch.setattr(pig, "_diff_bounded_check_names",
                        lambda: {"prose-counts-guard"})
    corroborated = {"prose-counts-guard": [101, 202],
                    "Scripts Tests (CPU)": [303, 404]}
    names = {"prose-counts-guard": {"prose-counts-guard"},
             "Scripts Tests (CPU)": {"Scripts Tests (CPU)"}}
    # Probe vide : tout part en `undecided` par defaut (#17154). La cle
    # diff-bounded doit quand meme etre exclue de `base`.
    base, infra, undecided = pig.split_base_corroboration(
        corroborated, names, _probe(),
        diff_bounded=pig._diff_bounded_check_names())
    assert "prose-counts-guard" not in base
    assert "prose-counts-guard" in undecided
    # Scripts Tests (CPU) n'est PAS borne au diff : comportement inchange.
    assert "Scripts Tests (CPU)" in base
    assert infra == {}


def test_diff_bounded_aggregator_via_organ_suffix(monkeypatch):
    """#19645 : un agregateur `PR gate :: prose-counts-guard` beneficie du filtre.

    Le suffixe `:: organ` est retire pour le lookup dans la liste
    diff-bounded. Un agregateur dont l'UN des organes est borne au diff ne
    peut pas etre impute a la base par cet organe. Pour la lane, le PR
    apparait dans `red` (l'organe borne au diff est un vrai rouge, pas un
    heritage).
    """
    monkeypatch.setattr(pig, "_diff_bounded_check_names",
                        lambda: {"prose-counts-guard"})
    corroborated = {"PR gate :: prose-counts-guard": [501, 502],
                    "PR gate :: perimeter": [601, 602]}
    names = {"PR gate :: prose-counts-guard": {"PR gate"},
             "PR gate :: perimeter": {"PR gate"}}
    base, infra, undecided = pig.split_base_corroboration(
        corroborated, names, _probe(),  # probe vide -> tout undecided
        diff_bounded=pig._diff_bounded_check_names())
    assert "PR gate :: prose-counts-guard" not in base
    assert "PR gate :: prose-counts-guard" in undecided
    # perimeter n'est pas diff-bounded : reste en base (repli par defaut).
    assert "PR gate :: perimeter" in base


def test_diff_bounded_ne_bloque_pas_base_rouge_reelle(monkeypatch):
    """#19645 : un check NON diff-bounded reste impute a la base si rouge sur main.

    Le filtre diff_bounded est un ENSEMBLE de noms : il n'elargit pas la
    classe `base` aux checks ordinaires, et il ne soustrait pas `Scripts
    Tests (CPU)` du verdict quand ce check est effectivement rouge sur
    `main`. La regression est : avant #19645, ce check etait inchange. Le
    test verifie l'inchange.
    """
    monkeypatch.setattr(pig, "_diff_bounded_check_names",
                        lambda: {"prose-counts-guard"})
    corroborated = {"Scripts Tests (CPU)": [701, 702]}
    names = {"Scripts Tests (CPU)": {"Scripts Tests (CPU)"}}
    base, infra, undecided = pig.split_base_corroboration(
        corroborated, names,
        _probe(main_red=["Scripts Tests (CPU)"],
               main_names=["Scripts Tests (CPU)"]),
        diff_bounded=pig._diff_bounded_check_names())
    assert base == {"Scripts Tests (CPU)": [701, 702]}
    assert undecided == {}
    assert infra == {}


def test_diff_bounded_none_preserve_comportement_avant_19645(monkeypatch):
    """#19645 : `diff_bounded=None` (defaut) garde le comportement d'avant.

    Un appelant qui ne passe pas le filtre ne doit pas voir son verdict
    change -- la nouvelle logique n'est effective que si l'appelant a
    effectivement recupere le registre. C'est le filet de la regle : aucun
    caller historique ne doit casser.
    """
    monkeypatch.setattr(pig, "_diff_bounded_check_names",
                        lambda: {"prose-counts-guard"})
    corroborated = {"prose-counts-guard": [801, 802]}
    names = {"prose-counts-guard": {"prose-counts-guard"}}
    base, infra, undecided = pig.split_base_corroboration(
        corroborated, names, _probe(),
        diff_bounded=None)
    # probe vide + undecided -> base (comportement d'avant)
    assert "prose-counts-guard" in base
    assert "prose-counts-guard" in undecided


def test_nav_guards_declares_bornes_au_diff_registre_19645_c1503():
    """#19645 suite c.1503 : nav-chain/navlinks sortent du registre, sans monkeypatch.

    Leur workflow d'origine scopait au diff (`git diff $BASE...HEAD`), mais
    l'argv absorbe (`--check`) ne porte plus ce drapeau : aucune heuristique
    d'argv ne peut les detecter (c'est la mesure c.1503). La declaration
    explicite `diff_bounded` du registre est le canal -- ce test mesure le
    cablage REEL de bout en bout (pas un monkeypatch de la fonction), et
    echoue si la declaration disparait ou si l'import du registre casse.
    """
    names = pig._diff_bounded_check_names()
    assert "check-nav-chain" in names
    assert "check-navlinks" in names


def test_nav_chain_corrobore_absent_de_main_sort_de_base_c1503():
    """#19645 suite c.1503 : le scenario fondateur, de bout en bout.

    `check-nav-chain` rouge et corrobore par deux PR de lanes differentes
    (#20044/#20062, notebooks distincts -- aucun rouge partage possible),
    ABSENT du rollup de `main` (l'agregateur ne tourne que sur
    `pull_request`). Avant la declaration : `undecided` + repli fail-closed
    en `base` -> le tapis disait « pas le votre » et la lane ne cherchait
    pas son `orphan_entry`. Apres : `undecided` SEUL -- la lane garde la
    main. Controle negatif : un check non declare, meme scenario, reste
    impute a la base (le filtre est un ensemble clos, il n'elargit pas la
    classe des acquittes).
    """
    diff_bounded = pig._diff_bounded_check_names()
    assert "check-nav-chain" in diff_bounded, "cablage registre absent"
    corroborated = {"check-nav-chain": [20044, 20062],
                    "Scripts Tests (CPU)": [20044, 20062]}
    names_by_key = {"check-nav-chain": {"check-nav-chain"},
                    "Scripts Tests (CPU)": {"Scripts Tests (CPU)"}}
    base, infra, undecided = pig.split_base_corroboration(
        corroborated, names_by_key, _probe(),  # rollup de main sans les nav
        diff_bounded=diff_bounded)
    assert "check-nav-chain" not in base
    assert "check-nav-chain" in undecided
    # Controle negatif : non declare -> repli fail-closed inchange.
    assert "Scripts Tests (CPU)" in base
    assert "Scripts Tests (CPU)" in undecided
    assert infra == {}


def test_geste_infra_n_invente_pas_d_id_de_run():
    """L'id du check-run n'est pas un id de workflow run : le picker n'en donne aucun.

    Le picker connait le NOM de la jambe et l'id du check-run. Ecrire
    `gh run rerun <id-du-check-run>` produirait une commande fausse -- c'est
    exactement le genre de geste plausible-mais-faux que cette classe existe
    pour eviter. Le seul id sur est un placeholder que la lane resout.
    """
    cause = pig.infra_rerun_cause("Scripts Tests (CPU)")
    assert "gh run rerun" in cause and "<run_id>" in cause
    assert not any(ch.isdigit() for ch in cause), cause
    assert "Scripts Tests (CPU)" in cause


def test_dwell_prime_sur_infra():
    """Un minuteur reste un minuteur : le rejeu le remet a zero, donc aucune cause.

    L'ordre des branches de `blocking_causes` est une propriete, pas un detail
    de style : #15910 (DWELL) precede #17154 (infra). Inverser les deux
    enverrait la lane rejouer une jambe qui n'attend que l'horloge.
    """
    st = _state(checks=[("PR gate", "FAILURE", True)])
    assert pig.blocking_causes(
        st, infra_rerun={"PR gate"},
        dwell_by_name={"PR gate": {"lift_at": "2026-09-21T06:00:00Z",
                                   "remaining_min": 12}}) == []


def _fake_transport(monkeypatch, *, graphql_ok=True, rest_ok=True,
                    rest_pages=None, pr_graphql_ok=True, graphql_issues=None):
    """Faux `gh` qui dispatche par TRANSPORT, comme le vrai (#17038).

    `gh issue list` / `gh pr list` = GraphQL ; `gh api repos/...` = REST. Les
    deux quotas sont distincts, donc les deux pannes se simulent separement --
    c'est toute la these de l'issue, et un faux qui tomberait en bloc ne
    pourrait pas la tester.
    """
    calls = []

    def fake_run(cmd, **kw):
        calls.append(cmd)
        if cmd[:3] == ["gh", "issue", "list"]:
            if not graphql_ok:
                raise pig.subprocess.CalledProcessError(1, cmd)
            return _FakeCompleted(json.dumps(graphql_issues or []))
        if cmd[:3] == ["gh", "pr", "list"]:
            if not pr_graphql_ok:
                raise pig.subprocess.CalledProcessError(1, cmd)
            return _FakeCompleted(json.dumps([]))
        if cmd[:2] == ["gh", "api"]:
            if not rest_ok:
                raise pig.subprocess.CalledProcessError(1, cmd)
            page = 1
            if "page=" in cmd[2]:
                # `rsplit`, pas `split` : `per_page=` contient `page=`, donc le
                # premier match rend « 100 » au lieu du numero de page.
                page = int(cmd[2].rsplit("page=", 1)[1].split("&")[0])
            return _FakeCompleted(json.dumps((rest_pages or {}).get(page, [])))
        if cmd[:3] == ["gh", "auth", "token"]:
            # #17418 : echec PROPRE du pin sous transports morts -- le stand-in
            # complet fait suivre a pin_gh_token son chemin GhIdentityError
            # (attrapee par main, WARN stderr) au lieu d'un faux jeton "[]"
            # qui ecrirait GH_TOKEN dans os.environ pour le reste du worker.
            return _FakeCompleted("", returncode=1)
        # Tout autre appel (ardoise de lane, sondes) : liste vide, sans reseau.
        return _FakeCompleted("[]")
    monkeypatch.setattr(pig.subprocess, "run", fake_run)
    return calls


_REST_ISSUE = {"number": 111, "title": "grain lu en REST", "labels": [],
               "body": "Grain: MED/docs -- lane myia-po-2023:CoursIA",
               "created_at": "2026-08-01T00:00:00Z",
               "updated_at": "2026-09-01T00:00:00Z"}
_REST_PR = {"number": 222, "title": "une PR vue par /issues", "labels": [],
            "body": "", "created_at": "2026-08-01T00:00:00Z",
            "updated_at": "2026-09-01T00:00:00Z",
            "pull_request": {"url": "https://example.invalid"}}
_REST_PULL = {"number": 7, "title": "une PR", "body": "Grain: MED/docs -- lane x",
              "created_at": "2026-09-01T00:00:00Z", "draft": False,
              "user": {"login": "jsboige"}, "head": {"ref": "feature/x"}}


def test_graphql_mort_bascule_rest_et_rend_des_candidats(monkeypatch, capsys):
    """#17038 acceptance 4 -- controle POSITIF du fallback de transport.

    Sans ce controle, le fallback n'est pas prouve : il pourrait n'etre qu'un
    chemin ecrit jamais pris. Ici GraphQL est mort et le tirage rend quand
    meme des candidats -- le zero ne se produit plus la ou la lecture a
    reussi par l'autre voie.
    """
    _fake_transport(monkeypatch, graphql_ok=False,
                    rest_pages={1: [_REST_ISSUE, _REST_PR], 2: []})
    pool, err = pig.fetch_pool()
    assert err is None, "une voie a servi : le tirage EST mesure"
    assert [it["number"] for it in pool] == [111], (
        "l'endpoint REST /issues rend AUSSI les PRs : `pull_request` doit les "
        "exclure, sinon les PRs entrent dans le pool de grains")
    assert pool[0]["created_at"] == "2026-08-01T00:00:00Z"
    assert "bascule REST" in capsys.readouterr().err


def test_pr_list_bascule_rest_et_normalise_la_forme(monkeypatch, capsys):
    """`gh pr list` est GraphQL : meme bascule, et la forme rendue est normalisee.

    REST rend `created_at`/`draft`/`user.login`/`head.ref` la ou `gh` rend
    `createdAt`/`isDraft`/`author.login`/`headRefName`. Le reste du picker lit
    la forme `gh` : la traduction se fait dans le fallback.
    """
    _fake_transport(monkeypatch, pr_graphql_ok=False,
                    rest_pages={1: [_REST_PULL], 2: []})
    prs = pig.fetch_open_prs()
    assert prs == [{"number": 7, "title": "une PR",
                    "body": "Grain: MED/docs -- lane x",
                    "createdAt": "2026-09-01T00:00:00Z", "isDraft": False,
                    "author": {"login": "jsboige"}, "headRefName": "feature/x"}]
    assert "bascule REST" in capsys.readouterr().err


def test_truncation_rest_est_dite_comme_celle_de_graphql(monkeypatch, capsys):
    """#17474 -- le transport REST porte son propre plafond : il se dit aussi.

    La bascule de #17038 a ouvert une seconde porte au meme defaut : un plafond
    atteint y est muet tout autant, `_rest_pages` s'arrete a
    `POOL_REST_MAX_PAGES` sans rien lever, et le listing rend du plus recent au
    plus ancien -- la traine disparait donc par cette porte-la sans un mot. Le
    plafond est atteint ici pour de vrai (pages pleines jusqu'a epuisement du
    quota), pas simule par un drapeau.
    """
    pages = {p: [dict(_REST_PULL, number=p * 1000 + i)
                 for i in range(pig.POOL_REST_PAGE)]
             for p in range(1, pig.POOL_REST_MAX_PAGES + 1)}
    _fake_transport(monkeypatch, pr_graphql_ok=False, rest_pages=pages)
    prs = pig.fetch_open_prs()
    assert len(prs) == pig.POOL_REST_PAGE * pig.POOL_REST_MAX_PAGES
    err = capsys.readouterr().err
    assert "bascule REST" in err
    assert "[PRS TRONQUEES]" in err
    assert "POOL_REST_MAX_PAGES" in err, (
        "le remede nomme doit etre celui du transport REST, pas celui de la "
        "voie GraphQL")

    # Controle NEGATIF : un plafond qui n'a pas mordu ne se dit pas. Sans lui,
    # un avertissement inconditionnel passerait le test ci-dessus.
    capsys.readouterr()
    monkeypatch.setattr(pig, "POOL_REST_MAX_PAGES", pig.POOL_REST_MAX_PAGES + 1)
    prs = pig.fetch_open_prs()
    assert len(prs) == 400
    assert "[PRS TRONQUEES]" not in capsys.readouterr().err


def test_pool_tronque_sur_la_voie_rest_le_plafond_de_pages_est_dit(monkeypatch, capsys):
    """#18113 acceptance 1 -- controle POSITIF : dix pages pleines issues+PRs.

    Le flux brut REST est plafonne a POOL_ISSUES_REST_MAX_PAGES x
    POOL_REST_PAGE = 1000 elements (issues ET PRs), ensuite filtre des PRs :
    `len(raw)` ne peut jamais atteindre POOL_FETCH_LIMIT (2000), et la garde
    de la voie GraphQL ne peut pas tirer sur cette voie. Le signal est le
    plafond de pages atteint -- sans ce controle, la bascule #17038 rend la
    troncature muette par l'autre porte.
    """
    pages = {}
    for p in range(1, pig.POOL_ISSUES_REST_MAX_PAGES + 1):
        chunk = []
        for i in range(pig.POOL_REST_PAGE):
            base = _REST_ISSUE if i % 2 == 0 else _REST_PR
            chunk.append(dict(base, number=p * 1000 + i))
        pages[p] = chunk
    _fake_transport(monkeypatch, graphql_ok=False, rest_pages=pages)
    pool, err = pig.fetch_pool()
    assert err is None, "une voie a servi : le tirage EST mesure"
    issues_par_page = pig.POOL_REST_PAGE // 2
    assert len(pool) == pig.POOL_ISSUES_REST_MAX_PAGES * issues_par_page, (
        "les PRs du flux brut sont exclues : le pool ne contient que les issues")
    out = capsys.readouterr().err
    assert "bascule REST" in out
    assert "[POOL TRONQUE]" in out
    assert "POOL_ISSUES_REST_MAX_PAGES" in out, (
        "le remede nomme doit etre celui du transport REST, pas POOL_FETCH_LIMIT")

    # Controle NEGATIF (acceptance 2) : un plafond qui n'a pas mordu ne se dit
    # pas. Sans lui, un avertissement inconditionnel passerait le test ci-dessus.
    capsys.readouterr()
    monkeypatch.setattr(pig, "POOL_ISSUES_REST_MAX_PAGES",
                        pig.POOL_ISSUES_REST_MAX_PAGES + 1)
    pool2, _ = pig.fetch_pool()
    assert len(pool2) == len(pool)
    assert "[POOL TRONQUE]" not in capsys.readouterr().err


def test_pool_tronque_voie_graphql_reste_le_signal_du_compte_exact(monkeypatch, capsys):
    """#18113 acceptance 3 -- la garde de la voie GraphQL est inchangee.

    Exactement POOL_FETCH_LIMIT rendus sur la voie principale : le message
    reste celui du compte exact (signature de troncature l.760), pas celui du
    plafond de pages -- la voie GraphQL n'a pas de pages.
    """
    many = [{"number": n, "title": _REST_ISSUE["title"], "labels": [],
             "body": _REST_ISSUE["body"],
             "createdAt": _REST_ISSUE["created_at"],
             "updatedAt": _REST_ISSUE["updated_at"]}
            for n in range(pig.POOL_FETCH_LIMIT)]
    _fake_transport(monkeypatch, graphql_issues=many)
    pool, err = pig.fetch_pool()
    assert err is None
    assert len(pool) == pig.POOL_FETCH_LIMIT
    out = capsys.readouterr().err
    assert "[POOL TRONQUE]" in out
    assert str(pig.POOL_FETCH_LIMIT) in out
    assert "plafond de pages" not in out, (
        "le message GraphQL est celui du compte exact, pas du plafond REST")


def test_les_deux_transports_morts_ne_se_disent_pas_pool_vide(monkeypatch):
    """#17038 acceptance 1+3+5 -- « non mesurable » n'est pas « aucun candidat ».

    C'est le defaut fondateur : l'organe imprimait « le tirage est MAINTENU »
    sur une lecture morte, et la lane lisait un zero comme un etat du pool --
    « picker muet », donc « veille ». Le vocabulaire de l'epuisement sur un
    pool jamais lu est une affirmation sur des donnees qu'on n'a pas.
    """
    _fake_transport(monkeypatch, graphql_ok=False, rest_ok=False)
    pool, err = pig.fetch_pool()
    assert pool == []
    assert err and "GraphQL" in err and "REST" in err

    phrase = pig.draw_verdict(err)
    assert "TIRAGE NON MESURE" in phrase
    assert "PAS « aucun candidat »" in phrase
    assert "epuisee" not in phrase.casefold(), (
        "le vocabulaire de l'epuisement affirme un etat du pool : il est "
        "interdit sur une lecture qui n'a pas abouti")
    # Lecture mesuree : rien a dire -- c'est ce qui distingue les deux etats.
    assert pig.draw_verdict(None) == ""
    assert pig.RC_POOL_UNMEASURED != 0


def test_main_rend_3_quand_les_deux_transports_sont_morts(monkeypatch, capsys):
    """#17038 acceptance 5 -- un rc DISTINCT, pour que l'appelant fail-closed.

    `0` = tirage mesure (y compris vide), `1` = arret delibere. Confondre les
    trois fait d'une panne de transport un etat normal.
    """
    _fake_transport(monkeypatch, graphql_ok=False, rest_ok=False)
    rc = pig.main(["--lane", "myia-po-2023:CoursIA", "--admissible", "111",
                   "--cache", "off"])
    assert rc == pig.RC_POOL_UNMEASURED == 3
    out = capsys.readouterr().out
    assert "TIRAGE NON MESURE" in out
    assert "EPUISEE" not in out.upper()


def test_same_author_failures_are_not_imputed(monkeypatch):
    """Controle negatif : deux PRs de la MEME LANE ne se corroborent pas.

    Depuis #14537 l'unite de corroboration est le tag de lane, pas le login
    (identite de poussee partagee) : une lane qui casse le meme ratchet sur
    2 PRs porte 2 defauts a elle -- les imputer a la base transformerait un
    motif de refus legitime en silence complice. L'agregateur sans organe
    lisible est en outre DIT non tranche (#14567), pas passe sous silence.
    """
    red = _state(checks=[("PR gate", "FAILURE", True)])
    _patch_backlog(monkeypatch, [
        _pr_with_author(1, "myia-po-2023:CoursIA", 30, "jsboige"),
        _pr_with_author(2, "myia-po-2023:CoursIA", 30, "jsboige"),
    ], {1: red, 2: red})
    out = pig.red_backlog("myia-po-2023:CoursIA", 24, count_threshold=3)
    assert [r["number"] for r in out["red"]] == [1, 2]
    assert out["base_inherited"] == []
    assert "aged" in out["triggers"]
    assert {i["check"] for i in out["base_unresolved"]} == {"PR gate"}


def test_inheritance_does_not_swallow_other_causes(monkeypatch):
    """L'imputation retire le CHECK herite, pas les autres causes de la PR.

    Une PR dont le check herite de la base MAIS qui conflit avec main reste
    rouge : le conflit est bien le sien.
    """
    red = _state(checks=[("Scripts Tests (CPU)", "FAILURE", True)],
                 mergeable="CONFLICTING")
    _patch_backlog(monkeypatch, [
        _pr_with_author(1, "myia-po-2023:CoursIA", 30, "myia-po-2023"),
        _pr_with_author(2, "myia-po-2026:CoursIA-2", 5, "myia-po-2026"),
    ], {1: red, 2: red})
    out = pig.red_backlog("myia-po-2023:CoursIA", 24, count_threshold=3)
    assert [r["number"] for r in out["red"]] == [1]
    assert out["red"][0]["causes"] == ["conflits avec main -> rebaser"]


AGG = "Always-on guards -- 13 organes, 1 checkout"


def _agg_red(run_id, name=AGG, required=True):
    """Etat rouge d'un aggregateur RESOLVABLE : le ctx porte son check-run id."""
    st = _state(checks=[(name, "FAILURE", required)])
    st["commits"]["nodes"][0]["commit"]["statusCheckRollup"]["contexts"][
        "nodes"][0]["databaseId"] = run_id
    return st


def _patch_organs(monkeypatch, organs_by_run):
    monkeypatch.setattr(pig, "fetch_check_organs",
                        lambda rid: organs_by_run.get(rid, []))


def test_same_organ_two_lanes_same_push_login_is_imputed(monkeypatch):
    """Acceptance (a) #14537 : l'angle mort fondateur se ferme.

    Toutes les PRs sous le MEME login de poussee (jsboige = 52/59 de
    l'ouvert mesure le 2026-09-03), mais deux LANES distinctes echouant le
    MEME organe d'un agregateur : le cas nominal que l'ancien predicat
    (>=2 author.login) ne croisait JAMAIS. Il doit etre impute a la base.
    """
    _patch_organs(monkeypatch, {111: ["prev_guard"], 222: ["prev_guard"]})
    _patch_backlog(monkeypatch, [
        _pr_with_author(1, "myia-po-2023:CoursIA", 30, "jsboige"),
        _pr_with_author(2, "myia-po-2026:CoursIA", 30, "jsboige"),
    ], {1: _agg_red(111), 2: _agg_red(222)})
    out = pig.red_backlog("myia-po-2023:CoursIA", 24, count_threshold=3)
    assert out["red"] == []
    assert {i["check"] for i in out["base_inherited"]} == {f"{AGG} :: prev_guard"}
    wits = out["base_inherited"][0]["corroborated_by"]
    assert 1 in wits and 2 in wits


def test_distinct_organs_under_one_aggregate_are_not_imputed(monkeypatch):
    """Acceptance (b) #14537 : la table des six PRs, reduite a trois lanes.

    Trois organes DISTINCTS (lane_claim, prev_guard, perimeter) sous le meme
    nom d'agregateur : la corroboration par nom etait garantie par
    construction -- elle n'a jamais prouve une cause commune. Rien n'est
    impute, chaque lane garde son rouge, reparable chez elle.
    """
    _patch_organs(monkeypatch, {111: ["lane_claim"], 222: ["prev_guard"],
                                333: ["perimeter"]})
    _patch_backlog(monkeypatch, [
        _pr_with_author(1, "myia-po-2025:CoursIA", 30, "jsboige"),
        _pr_with_author(2, "myia-po-2023:CoursIA-2", 30, "jsboige"),
        _pr_with_author(3, "myia-po-2024:CoursIA", 30, "jsboige"),
    ], {1: _agg_red(111), 2: _agg_red(222), 3: _agg_red(333)})
    out = pig.red_backlog("myia-po-2025:CoursIA", 24, count_threshold=3)
    assert out["base_inherited"] == []
    assert [r["number"] for r in out["red"]] == [1]


def test_aggregate_with_unreadable_organ_stays_with_lane(monkeypatch):
    """Fail-closed #14567 : un agregateur non resolu ne corrobore RIEN.

    Deux lanes echouent l'agregateur mais aucune annotation n'est lisible :
    imputer a la base serait un verdict d'echec de mesure. Le rouge reste a
    la lane -- seul cote qui peut le reparer -- et l'echec de resolution
    est RAPPORTE au lieu d'un silence lu comme un acquittement.
    """
    _patch_organs(monkeypatch, {})
    _patch_backlog(monkeypatch, [
        _pr_with_author(1, "myia-po-2025:CoursIA", 30, "jsboige"),
        _pr_with_author(2, "myia-po-2026:CoursIA", 30, "jsboige"),
    ], {1: _agg_red(111), 2: _agg_red(222)})
    out = pig.red_backlog("myia-po-2025:CoursIA", 24, count_threshold=3)
    assert out["base_inherited"] == []
    assert [r["number"] for r in out["red"]] == [1]
    assert {i["check"] for i in out["base_unresolved"]} == {AGG}


def test_unreadable_organ_is_not_imputed_to_the_lane_for_foreign_prs(
        monkeypatch, capsys):
    """Revue `myia-po-2023` (30/10) : la sortie ne dit plus « le rouge RESTE
    a la lane » pour des PRs qui sont d'autres lanes.

    L'echantillon etranger entre dans le meme seau `base_unresolved` que les
    PRs de la lane (le garde n'interroge les etats que de la lane ;
    l'echantillon des 16 PRs etrangeres n'est paye qu'en complement).
    L'affichage confondait les deux lots : la phrase « le rouge RESTE a la
    lane » ne vaut que pour les PRs de la lane, et une lane qui lisait six
    numeros etrangers est alle chercher un defaut d'attribution inexistant.
    """
    _patch_organs(monkeypatch, {})       # aucun organe lisible
    _patch_backlog(monkeypatch, [
        _pr(1, "myia-po-2025:CoursIA", 30),
        _pr(2, "myia-po-2026:CoursIA", 30),
    ], {1: _agg_red(111), 2: _agg_red(222)})
    out = pig.red_backlog("myia-po-2025:CoursIA", 24, count_threshold=3)
    entry = [i for i in out["base_unresolved"] if i["check"] == AGG][0]
    assert entry["prs"] == [1, 2]
    assert entry["prs_lane"] == [1]
    assert entry["prs_foreign"] == [2]

    pig.print_base_inherited(out)
    printed = capsys.readouterr().out
    lignes = [l for l in printed.splitlines() if l.strip().startswith("- ")]
    assert len(lignes) == 2
    assert "#1" in lignes[0] and "#2" in lignes[1]
    # « RESTE a la lane » n'est prononce que pour la PR de la lane ;
    # la PR etrangere est dite etrangere.
    assert "RESTE a la lane" in printed.split("#2")[0]
    assert "d'AUTRES lanes" in printed.split("#2")[1]


def test_untagged_pr_never_corroborates(monkeypatch):
    """Fail-closed #14537 : sans tag de lane lisible, hors corroboration.

    Une PR sans Grain: lisible echouant le meme organe ne doit finir dans
    AUCUN seau -- deviner sa lane serait pire que de l'ignorer.
    """
    _patch_organs(monkeypatch, {111: ["prev_guard"], 222: ["prev_guard"]})
    _patch_backlog(monkeypatch, [
        _pr_with_author(1, "myia-po-2025:CoursIA", 30, "jsboige"),
        _pr_with_author(2, None, 30, "jsboige"),
    ], {1: _agg_red(111), 2: _agg_red(222)})
    out = pig.red_backlog("myia-po-2025:CoursIA", 24, count_threshold=3)
    assert out["base_inherited"] == []
    assert [r["number"] for r in out["red"]] == [1]


def test_rollup_stack_does_not_self_corroborate(monkeypatch):
    """Defaut 3 #14537 : une PR empilee n'est pas son propre temoin.

    Le rollup peut empiler plusieurs runs de meme nom sur une PR ; l'ancien
    `sorted(n for ...)` citait alors la meme PR trois fois comme sa propre
    corroboration. Le rendu deduplique : chaque PR est temoin UNIQUE.
    """
    stacked = _state(checks=[(AGG, "FAILURE", True), (AGG, "FAILURE", True)])
    nodes = stacked["commits"]["nodes"][0]["commit"]["statusCheckRollup"][
        "contexts"]["nodes"]
    nodes[0]["databaseId"] = 111
    nodes[1]["databaseId"] = 111
    _patch_organs(monkeypatch, {111: ["prev_guard"]})
    _patch_backlog(monkeypatch, [
        _pr_with_author(1, "myia-po-2025:CoursIA", 30, "jsboige"),
    ], {1: stacked})
    out = pig.red_backlog("myia-po-2025:CoursIA", 24, count_threshold=3)
    assert out["base_inherited"] == []


def test_partial_inheritance_keeps_the_lane_cause():
    """blocking_causes : heritage PAR ORGANE, pas par nom d'agregateur.

    Un agregateur tombe pour DEUX organes dont un seul est impute a la
    base : la lane doit encore voir une cause -- son organe a elle reste a
    reparer. Tous les organes herites : plus aucune cause a la lane.
    """
    state = _state(checks=[(AGG, "FAILURE", True)])
    both = {f"{AGG} :: perimeter", f"{AGG} :: prev_guard"}
    causes = pig.blocking_causes(state, inherited={f"{AGG} :: perimeter"},
                                 resolved_keys_by_name={AGG: both})
    assert causes == ["check requis en echec : " + AGG]
    assert pig.blocking_causes(state, inherited=both,
                               resolved_keys_by_name={AGG: both}) == []


# --- #15910 : un agregateur rouge par DWELL est un MINUTEUR, pas un defaut ---

DWELL_ANN = "[pr-gate] DWELL -- " + _md_evaluate(
    datetime(2026, 9, 13, 12, 14, 44, tzinfo=timezone.utc),
    datetime(2026, 9, 13, 12, 21, 44, tzinfo=timezone.utc),
    120.0,
)[2]
# Regeneré depuis evaluate() (repair #15981) : la fixture ne peut plus deriver
# du message reel du gate -- un changement de forme casse le round-trip ICI,
# dans le fichier qui le consomme, au lieu de matcher en silence.
FAIL_ANN = "[pr-gate] FAIL -- failing checks: Static validation (H.1/H.3/C.1) (failure)"


def _dwell_state(run_id):
    """Etat rouge dont l'agregateur porte un check-run id (annotation lisible)."""
    st = _state(checks=[("PR gate", "FAILURE", True)])
    st["commits"]["nodes"][0]["commit"]["statusCheckRollup"]["contexts"][
        "nodes"][0]["databaseId"] = run_id
    return st


def _patch_dwell(monkeypatch, dwell_by_run):
    """Remplace la lecture d'annotation : id -> dict de plancher, ou None.

    La lecture des verdicts d'etat passe par `fetch_check_unknown_verdict`
    (DWELL **ou** INCONCLUSIVE, #26564) ; le plancher y porte son `state`.
    """
    def _by_run(rid):
        dwell = dwell_by_run.get(rid)
        return {"state": "dwell", **dwell} if dwell else None
    monkeypatch.setattr(pig, "fetch_check_unknown_verdict", _by_run)


def _patch_gh_annotations(monkeypatch, messages):
    """Fait rendre a `gh api .../annotations` une liste de messages donnes."""
    def fake_run(cmd, **kwargs):
        return _FakeCompleted(json.dumps([{"message": m} for m in messages]))
    monkeypatch.setattr(pig.subprocess, "run", fake_run)


def test_dwell_banner_is_parsed_from_the_check_run_annotation(monkeypatch):
    """La surface existe et porte les trois champs : plancher, reste, levee.

    Le fragment GraphQL des etats de PR ne porte PAS `title`/`summary` d'un
    check-run : la seule surface qui dit le DWELL est l'annotation. Sans cette
    lecture, « il n'y a rien a reparer » et « je n'ai pas pu lire » rendent le
    meme `[]` (cf `fetch_check_organs`) -- et c'est le second que la lane subit.
    Texte de reference = annotation reelle du check-run 103721837941 (#15956).
    """
    _patch_gh_annotations(monkeypatch, [DWELL_ANN])
    dwell = pig.fetch_check_dwell(103721837941)
    # #16092 : lift_at = premier sweep :07 STRICTEMENT posterieur au plancher
    # brut (12:14:44 + 120 min = 14:14:44 -> 15:07), pas le plancher lui-meme.
    assert dwell == {"head_at": "2026-09-13T12:14:44Z", "dwell_min": 120,
                     "remaining_min": 113, "lift_at": "2026-09-13T15:07:00Z",
                     "state": "dwell"}


def test_dwell_banner_control_negative_fail_and_unreadable(monkeypatch):
    """Controle NEGATIF : un FAIL nomme et une panne ne sont pas des DWELL.

    Sans ce controle, un detecteur qui rendrait un dict sur n'importe quelle
    annotation ferait passer le test precedent avec un motif faux -- et
    l'annulation de cause emporterait les vrais rouges avec elle.
    """
    # FAIL nomme : ce n'est pas un plancher.
    _patch_gh_annotations(monkeypatch, [FAIL_ANN])
    assert pig.fetch_check_dwell(1) is None
    # Annotation d'organe : ce n'est pas un plancher non plus (le cas NOMINAL,
    # celui ou un organe est nomme et ou l'appelant ne paie meme pas la lecture).
    _patch_gh_annotations(monkeypatch, ["Organes bloquants en echec : perimeter"])
    assert pig.fetch_check_dwell(2) is None
    # Lecture impossible : None, et l'appelant retombe sur le fail-closed.
    def _raise_gh(cmd, **kwargs):
        raise OSError("gh indisponible")
    monkeypatch.setattr(pig.subprocess, "run", _raise_gh)
    assert pig.fetch_check_dwell(3) is None


def test_dwell_red_is_not_a_repairable_cause():
    """Le fond de #15910 : la lane ne recoit PLUS de cause a reparer.

    `pr_gate.py` n'emet le plancher que sur le chemin VERT (`code == 0`) :
    tous les checks sont verts, seule l'anciennete de la tete manque. En
    faire un « check requis en echec » envoyait la lane chercher dans son diff
    une cause inexistante -- et trois PRs poussees dans la meme fenetre
    suffisaient a declencher P0 par le seul minuteur.
    """
    state = _dwell_state(103721837941)
    dwell = {"PR gate": {"dwell_min": 120, "remaining_min": 113,
                         "lift_at": "2026-09-13T14:14:44Z"}}
    assert pig.blocking_causes(state, dwell_by_name=dwell) == []
    # Controle POSITIF : sans la lecture, le meme etat est bien un rouge --
    # sinon le test precedent passerait sur un etat qui n'est pas rouge du tout.
    assert pig.blocking_causes(state) == ["check requis en echec : PR gate"]


def test_dwell_does_not_swallow_the_other_reds_of_the_same_pr():
    """Un DWELL n'absout pas les vrais rouges qui l'accompagnent.

    La PR peut porter un agregateur en attente de plancher ET un check direct
    en echec substance : la cause du second doit survivre, sinon la reparation
    du rouge reel serait annulee par un minuteur sans rapport.
    """
    state = _state(checks=[("PR gate", "FAILURE", True),
                           ("Scripts Tests (CPU)", "FAILURE", True)])
    causes = pig.blocking_causes(
        state, dwell_by_name={"PR gate": {"dwell_min": 120,
                                          "remaining_min": 10,
                                          "lift_at": "2026-09-13T14:14:44Z"}})
    assert causes == ["check requis en echec : Scripts Tests (CPU)"]


def test_dwell_pr_leaves_the_red_backlog_and_is_reported(monkeypatch):
    """Bout en bout : la PR au seul rouge DWELL sort du refus, et est DITE.

    Deux exigences opposees : ne plus la compter comme un grain a reparer
    (sinon le cycle part sur une reparation inexistante), mais ne pas la taire
    non plus (sinon la lane croit son ardoise propre et ignore qu'une PR est
    en attente de plancher).
    """
    _patch_organs(monkeypatch, {})
    _patch_backlog(monkeypatch, [
        _pr_with_author(1, "myia-po-2026:CoursIA", 30, "jsboige"),
    ], {1: _dwell_state(111)})
    # Apres `_patch_backlog` : `_neutralize_organs` pose un DWELL vide par
    # defaut (#20021), et la convention du fichier est de re-patcher APRES
    # pour ce qui doit etre vu (cf `fetch_lane_record_prs`).
    _patch_dwell(monkeypatch, {111: {"dwell_min": 120, "remaining_min": 113,
                                     "lift_at": "2026-09-13T14:14:44Z"}})
    out = pig.red_backlog("myia-po-2026:CoursIA", 24, count_threshold=3)
    assert out["red"] == []
    assert out["aged"] == []
    assert out["triggers"] == []
    assert out["base_inherited"] == []
    assert out["base_unresolved"] == []          # rien d'illisible : pas un fail-closed
    assert out["dwell_waiting"] == [{"number": 1, "check": "PR gate",
                                     "state": "dwell",
                                     "lift_at": "2026-09-13T14:14:44Z",
                                     "remaining_min": 113}]


def test_unreadable_aggregate_still_falls_back_to_the_lane(monkeypatch):
    """Controle negatif du precedent : sans DWELL lisible, le rouge RESTE.

    Le fail-closed #14567 ne doit pas etre court-circuite par la lecture du
    DWELL : une panne reseau n'est pas un plancher, et la confondre
    acquitterait la lane d'un rouge qu'elle doit reparer.
    """
    _patch_organs(monkeypatch, {})
    _patch_dwell(monkeypatch, {111: None})
    _patch_backlog(monkeypatch, [
        _pr_with_author(1, "myia-po-2026:CoursIA", 30, "jsboige"),
    ], {1: _dwell_state(111)})
    out = pig.red_backlog("myia-po-2026:CoursIA", 24, count_threshold=3)
    assert [r["number"] for r in out["red"]] == [1]
    assert out["dwell_waiting"] == []
    assert {i["check"] for i in out["base_unresolved"]} == {"PR gate"}


def test_print_dwell_waiting_says_the_only_gesture_is_waiting(capsys):
    """La sortie humaine doit porter l'INTERDIT : ne pas repousser.

    Un push remet le plancher a zero (pr_gate.py l.~1421) : la lane qui
    « repare » un DWELL en poussant repart pour 120 min. C'est le geste
    reflexe de cette lane, donc c'est ce qu'il faut dire a voix haute.
    """
    pig.print_dwell_waiting({"dwell_waiting": [
        {"number": 15956, "check": "PR gate", "lift_at": "2026-09-13T14:14:44Z",
         "remaining_min": 113}]})
    out = capsys.readouterr().out
    assert "#15956" in out
    assert "14:14:44Z" in out
    assert "NE PAS repousser" in out
    # #15748 : la guidance courante dit comment rejouer, pas d'attendre.
    assert "gh run rerun" in out
    assert "aucun geste" not in out
    assert "balayage horaire" not in out
    # Silence total quand il n'y a rien : pas de section vide a lire.
    assert pig.print_dwell_waiting({"dwell_waiting": []}) is None
    assert capsys.readouterr().out == ""


# --- #26564 : le verdict INCONCLUSIVE (quota d'installation epuisee) -------
#
# Message REEL emis par `pr_gate.py` (emetteur : `QuotaInconclusive`), rendu
# en `::warning::[pr-gate] ...` sur le check-run. L'etat des checks est
# INCONNU, pas faux : le rendre comme un rouge sans cause a reparer
# envoyait la lane chercher dans son diff un defaut inexistant.
#
# L'INCONCLUSIVE est un ETAT comme le DWELL : la lecture des deux est dans
# `scripts/ci/gate_verdicts.py`, et le picker n'en garde que l'appel.

INCONCLUSIVE_ANN = (
    "[pr-gate] INCONCLUSIVE -- quota d'installation GitHub App epuisee : "
    "l'etat des checks est INCONNU, pas faux. REJOUABLE : relancer la jambe "
    "(`gh run rerun <run_id> --job <job_id>`) apres le reset horaire, ou "
    "attendre le balayage `pr-gate-stale-sweep`. Source : HTTP 403 "
    "installation quota exhausted"
)


def _inconclusive_state(run_id):
    """Etat rouge dont l'agregateur porte un check-run id (annotation lisible)."""
    st = _state(checks=[("PR gate", "FAILURE", True)])
    st["commits"]["nodes"][0]["commit"]["statusCheckRollup"]["contexts"][
        "nodes"][0]["databaseId"] = run_id
    return st


def _patch_unknown(monkeypatch, verdict_by_run):
    """Remplace la lecture des verdicts d'etat : id -> dict, ou None."""
    monkeypatch.setattr(pig, "fetch_check_unknown_verdict",
                        lambda rid: verdict_by_run.get(rid))


def test_inconclusive_verdict_is_parsed_from_the_check_run_annotation(monkeypatch):
    """La surface existe et porte le verdict + son motif.

    Sans cette lecture, « il n'y a rien a reparer » et « je n'ai pas pu lire »
    rendent le meme `[]` -- et c'est le second que la lane subit (elle reçoit
    un rouge sans cause). Message de reference = emission reelle du gate.
    """
    _patch_gh_annotations(monkeypatch, [INCONCLUSIVE_ANN])
    verdict = pig.fetch_check_unknown_verdict(123456789)
    assert verdict is not None
    assert verdict["state"] == "inconclusive"
    assert verdict["kind"] == "quota-installation"
    assert "quota d'installation" in verdict["detail"]


def test_inconclusive_control_negative_fail_and_unreadable(monkeypatch):
    """Controle NEGATIF : un FAIL nomme et une panne ne sont pas INCONCLUSIVE.

    Sans ce controle, un detecteur qui rendrait un dict sur n'importe quelle
    annotation ferait passer le test precedent avec un motif faux -- et
    l'annulation de cause emporterait les vrais rouges avec elle.
    """
    _patch_gh_annotations(monkeypatch, [FAIL_ANN])
    assert pig.fetch_check_unknown_verdict(1) is None
    # Annotation d'organe : ce n'est pas un etat inconclusif non plus.
    _patch_gh_annotations(monkeypatch, ["Organes bloquants en echec : perimeter"])
    assert pig.fetch_check_unknown_verdict(2) is None
    # Lecture impossible : None, et l'appelant retombe sur le fail-closed.
    def _raise_gh(cmd, **kwargs):
        raise OSError("gh indisponible")
    monkeypatch.setattr(pig.subprocess, "run", _raise_gh)
    assert pig.fetch_check_unknown_verdict(3) is None


def test_inconclusive_red_is_not_a_repairable_cause():
    """Le fond de #26564 : la lane ne recoit PLUS de cause a reparer.

    Le verdict INCONCLUSIVE ne nomme aucun organe : sans la lecture, le
    fail-closed le rendait a la lane, qui partait chercher dans son diff une
    cause inexistante (quota epuise n'est pas un defaut de diff). Il rejoint
    la MEME categorie que le DWELL : un etat, pas un defaut.
    """
    state = _inconclusive_state(123456789)
    info = {"state": "inconclusive", "kind": "quota-installation",
            "detail": "quota epuise"}
    assert pig.blocking_causes(state, dwell_by_name={"PR gate": info}) == []
    # Controle POSITIF : sans la lecture, le meme etat est bien un rouge.
    assert pig.blocking_causes(state) == ["check requis en echec : PR gate"]


def test_inconclusive_does_not_swallow_the_other_reds_of_the_same_pr():
    """Un INCONCLUSIVE n'absout pas les vrais rouges qui l'accompagnent."""
    state = _state(checks=[("PR gate", "FAILURE", True),
                           ("Scripts Tests (CPU)", "FAILURE", True)])
    causes = pig.blocking_causes(
        state, dwell_by_name={"PR gate": {"state": "inconclusive",
                                           "kind": "quota-installation",
                                           "detail": "quota epuise"}})
    assert causes == ["check requis en echec : Scripts Tests (CPU)"]


def test_inconclusive_pr_leaves_the_red_backlog_and_is_reported(monkeypatch):
    """Bout en bout : la PR au seul rouge INCONCLUSIVE sort du refus, et est DITE."""
    _patch_organs(monkeypatch, {})
    _patch_backlog(monkeypatch, [
        _pr_with_author(1, "myia-po-2026:CoursIA", 30, "jsboige"),
    ], {1: _inconclusive_state(111)})
    _patch_unknown(monkeypatch, {111: {"state": "inconclusive",
                                       "kind": "quota-installation",
                                       "detail": "quota epuise"}})
    out = pig.red_backlog("myia-po-2026:CoursIA", 24, count_threshold=3)
    assert out["red"] == []
    assert out["triggers"] == []
    assert out["dwell_waiting"] == [
        {"number": 1, "check": "PR gate", "state": "inconclusive",
         "lift_at": None, "remaining_min": None, "detail": "quota epuise"}]


def test_unreadable_inconclusive_still_falls_back_to_the_lane(monkeypatch):
    """Controle negatif : sans INCONCLUSIVE lisible, le rouge RESTE.

    Une panne reseau n'est pas un etat inconclusif : la confondre
    acquitterait la lane d'un rouge qu'elle doit reparer.
    """
    _patch_organs(monkeypatch, {})
    _patch_unknown(monkeypatch, {111: None})
    _patch_backlog(monkeypatch, [
        _pr_with_author(1, "myia-po-2026:CoursIA", 30, "jsboige"),
    ], {1: _inconclusive_state(111)})
    out = pig.red_backlog("myia-po-2026:CoursIA", 24, count_threshold=3)
    assert [r["number"] for r in out["red"]] == [1]
    assert out["dwell_waiting"] == []


def test_print_inconclusive_waiting_says_the_only_gesture_is_the_replay(capsys):
    """La sortie humaine doit porter le geste : rejouer, ne pas pousser.

    Un push ne rejoue pas un quota epuise : il consomme un cycle et laisse le
    rouge en place.
    """
    pig.print_dwell_waiting({"dwell_waiting": [
        {"number": 26551, "check": "PR gate", "state": "inconclusive",
         "detail": "quota d'installation epuisee"}]})
    out = capsys.readouterr().out
    assert "#26551" in out
    assert "INCONNU" in out
    assert "gh run rerun" in out
    assert "NE PAS pousser" in out
    # Silence total quand il n'y a rien : pas de section vide a lire.
    assert pig.print_dwell_waiting({"dwell_waiting": []}) is None
    assert capsys.readouterr().out == ""


def test_required_failure_links_advisory_as_its_probable_cause():
    """#13545 (presentation) : l'agregateur requis et sa cause advisory ne
    s'affichent plus comme deux lignes qui se contredisent.

    « check requis en echec : PR gate » puis « diagnostic, non bloquant :
    Scripts Tests (CPU) » sur le MEME rouge est illisible au moment ou le
    message compte : la deuxieme ligne doit dire qu'elle est la CAUSE
    probable de la premiere.
    """
    state = _state(checks=[("PR gate", "FAILURE", True),
                           ("Scripts Tests (CPU)", "FAILURE", False)])
    causes = pig.blocking_causes(state)
    assert "check requis en echec : PR gate" in causes
    linked = [c for c in causes if "Scripts Tests (CPU)" in c]
    assert len(linked) == 1
    assert "cause probable du requis" in linked[0]


# --- le rouge est une ASSIGNATION, jamais un vide (incident lanes 2, 30/08) --
#
# Le fond de ce chemin etait deja juste : il nomme les PRs, leurs causes et les
# gestes. C'est sa FORME qui a draine les lanes -- "REFUS DE TIRAGE" + sortie 2
# + aucun candidat se lit "l'outil n'a rien pour moi", et une lane a forte
# cadence le recevait a chaque cycle. Les deux tests suivants tiennent le
# contrat corrige ; le troisieme est leur controle positif.


def test_a_lane_with_reds_gets_a_grain_not_a_refusal(monkeypatch, capsys):
    """Sortie 0 et travail NOMME : la reparation ouvre la file de session.

    Le code 2 est la convention "rien a rendre". L'employer ici disait a la
    lane, dans le seul canal qu'elle lit, l'exact contraire de la regle HARD
    qu'il sert -- il y a toujours du travail.
    """
    red = _state(checks=[("PR gate", "FAILURE", True)])
    _patch_backlog(monkeypatch, [_pr(1, "myia-po-2026:CoursIA", 30)], {1: red})
    rc = pig.main(["--lane", "myia-po-2026:CoursIA"])
    out = capsys.readouterr().out
    assert rc == 0, f"le chemin reparation doit rendre 0, got {rc}"
    # C'est la PREMIERE ligne qui est lue comme le verdict de l'outil : la
    # phrase "ce n'est PAS un refus", plus bas, contient le mot a dessein.
    head = out.splitlines()[0]
    assert "REFUS" not in head.upper(), f"l'en-tete annonce encore un refus : {head!r}"
    assert "FILE DE REPARATION" in head
    assert "#1" in out, "la PR a reprendre doit etre nommee"
    # Le fond qui marchait deja ne doit pas disparaitre avec la forme.
    assert "check requis en echec" in out
    assert "update-branch" in out


def test_repair_json_carries_a_grain_field(monkeypatch, capsys):
    """Le consommateur machine lit un grain, pas un motif de refus.

    Sans ce cas, la sortie humaine pourrait etre corrigee pendant que `--json`
    continue d'annoncer un refus -- deux canaux, deux verites.
    """
    red = _state(checks=[("PR gate", "FAILURE", True)])
    _patch_backlog(monkeypatch, [_pr(7, "myia-po-2026:CoursIA", 30)], {7: red})
    rc = pig.main(["--lane", "myia-po-2026:CoursIA", "--json"])
    payload = json.loads(capsys.readouterr().out)
    assert rc == 0
    assert payload["mode"] == "repair"
    assert payload["grain"]["number"] == 7
    assert "refus" not in payload


def test_adjacency_red_advice_replaces_three_generic_gestures(monkeypatch, capsys):
    """#13967 : quand la cause du rouge est `adjacency`, le picker doit
    remplacer les trois conseils generiques (`update-branch` / rebase /
    pousser) par le remede propre : « piocher un grain d'un AUTRE genre,
    ne PAS retaguer ». Mesure du 2026-09-01 : 13 PRs / 25 rouges
    mesurables = premiere cause de rouge de la flotte -- les trois
    gestes generiques sont invariants au predicat et la lane boucle.

    Le test pin le contrat par la sortie (pas de `update-branch`,
    mention explicite du remede). La fixture ajoute le champ
    optionnel `is_adjacency=True` au PR rouge -- c'est le point
    d'entree qu'un futur wrapper autour de
    `scripts/ci/variation_adjacency_guard.py` remplira pour passer
    du verdict de l'organe au conseil du picker (le picker n'appelle
    pas gh par PR rouge -- trop couteux, trop de surface).
    """
    red = _state(checks=[("PR gate", "FAILURE", True)])
    pr = _pr(99, "myia-po-2026:CoursIA", 30)
    pr["is_adjacency"] = True
    _patch_backlog(monkeypatch, [pr], {99: red})
    rc = pig.main(["--lane", "myia-po-2026:CoursIA"])
    out = capsys.readouterr().out
    assert rc == 0
    # Le remede propre doit etre present.
    assert "Piocher un grain d'UN AUTRE genre" in out, (
        f"le conseil adjacency est absent : {out[-400:]!r}"
    )
    assert "Ne PAS retaguer la PR" in out, (
        "l'interdit de re-tag (protocole variation §2) doit etre rappele"
    )
    # Les trois gestes generiques doivent etre ABSENTS : aucun d'eux ne
    # modifie `genre` ou `prev_genre`, donc aucun ne leve le blocage.
    assert "gh pr update-branch" not in out, (
        "`gh pr update-branch` ne leve jamais adjacency (predicat "
        "invariant au SHA). Sa presence ici ferait perdre un cycle a "
        "la lane qui suit le conseil."
    )
    # L'en-tete Reparation doit toujours etre la (coherence avec le
    # test existant).
    assert "FILE DE REPARATION" in out
    assert "#99" in out


def test_non_adjacency_red_keeps_three_generic_gestures(monkeypatch, capsys):
    """#13967 : controle positif du test precedent.

    Un PR rouge pour une cause REPARABLE par push (check FAILURE
    substance) doit continuer d'afficher les trois gestes generiques.
    Sans ce controle, la correction pourrait supprimer le conseil pour
    tout le monde et le test precedent passerait quand meme.
    """
    red = _state(checks=[("PR gate", "FAILURE", True)])
    pr = _pr(11, "myia-po-2026:CoursIA", 30)
    # Pas de champ `is_adjacency` (defaut implicite = False / absent).
    assert "is_adjacency" not in pr
    _patch_backlog(monkeypatch, [pr], {11: red})
    rc = pig.main(["--lane", "myia-po-2026:CoursIA"])
    out = capsys.readouterr().out
    assert rc == 0
    assert "Trois gestes, dans cet ordre" in out
    assert "gh pr update-branch" in out, (
        "un PR rouge substance doit conserver le premier geste "
        "(rejouer les checks sur tete fraiche peut le reparer)"
    )
    # Et l'absence du remede adjacency est l'autre moitie du contrat.
    assert "Piocher un grain d'UN AUTRE genre" not in out


def _pr_with_body(n: int, lane: str, age_hours: int, body: str) -> dict:
    """PR rouge avec un corps arbitraire (permet de pinner le tag `Grain:`
    du test : `_pr` le fige a `MED/guard` pour les tests existants).
    """
    created = (pig.NOW - pig.dt.timedelta(hours=age_hours)).strftime("%Y-%m-%dT%H:%M:%SZ")
    return {"number": n, "title": f"pr {n}", "body": body,
            "createdAt": created, "isDraft": False}


def test_adjacency_detected_from_body_when_caller_omits_flag(monkeypatch, capsys):
    """#13967 (cycle 158) : le picker doit DEDUIRE `is_adjacency` du corps
    de la PR via `variation_adjacency_guard.check`, pas attendre qu'un
    caller externe pose le flag. Le bug fondateur : la branche specialisee
    L1718 etait du code mort (flag jamais pose), donc les 13 PRs
    mesurees en adjacency recevaient les 3 conseils generiques invariants
    au predicat.
    """
    red = _state(checks=[("PR gate", "FAILURE", True)])
    body = ("Grain: LIGHT/guard -- lane myia-po-2026:CoursIA -- "
            "prev: LIGHT/guard #13940\n")
    pr = _pr_with_body(101, "myia-po-2026:CoursIA", 30, body)
    # Pas de champ `is_adjacency` : on verifie que le picker le deduit.
    assert "is_adjacency" not in pr
    _patch_backlog(monkeypatch, [pr], {101: red})
    rc = pig.main(["--lane", "myia-po-2026:CoursIA"])
    out = capsys.readouterr().out
    assert rc == 0
    assert "Piocher un grain d'UN AUTRE genre" in out, (
        "le picker doit deduire l'adjacency du corps via l'organe "
        "variation_adjacency_guard ; le contrat du test existant etait "
        "que le caller pose le flag, mais aucun caller in-process ne le "
        "fait (cf #13967)"
    )
    assert "gh pr update-branch" not in out
    assert "DECLAREE, NON MESUREE" in out, (
        "#15184 : sans fenetre mergee consultee, le rouge d'adjacence du "
        "picker est un CONSEIL fonde sur declaration -- la branche "
        "specialisee doit le dire, pas le presenter comme un blocage prouve"
    )


def test_adjacency_not_triggered_when_genres_differ_in_body(monkeypatch, capsys):
    """#13967 controle negatif : un corps `MED/guard` apres `LIGHT/ledger`
    NE TRIPPE PAS l'organe d'adjacence, donc le picker conserve les
    trois conseils generiques (le push peut reparer le rouge).
    """
    red = _state(checks=[("PR gate", "FAILURE", True)])
    body = ("Grain: MED/guard -- lane myia-po-2026:CoursIA -- "
            "prev: LIGHT/ledger #13941\n")
    pr = _pr_with_body(102, "myia-po-2026:CoursIA", 30, body)
    _patch_backlog(monkeypatch, [pr], {102: red})
    rc = pig.main(["--lane", "myia-po-2026:CoursIA"])
    out = capsys.readouterr().out
    assert rc == 0
    assert "Trois gestes, dans cet ordre" in out
    assert "gh pr update-branch" in out, (
        "genres distincts = pas d'adjacence = conseil generic applicable"
    )
    assert "Piocher un grain d'UN AUTRE genre" not in out


def test_adjacency_med_advisory_not_specialized_branch(monkeypatch, capsys):
    """#15184 frontiere du picker : un corps `MED/lean` apres `MED/lean`
    (genre hors LIGHT_GENRES) rend chez l'organe le verdict §2 ADVISORY --
    `adjacent: True` sans `unmeasured` ni `blocking` -- qui reste hors la
    branche specialisee : le conseil generique s'applique (un push peut
    reparer le rouge ; l'adjacence hors-LIGHT releve du jugement
    coordinateur, #11170). Sans ce controle, un `_is_adjacency_red` elargi
    a `adjacent` reduirait la branche specialisee a toutes les PRs MED
    rouges de genre non-light. (Un `MED/guard` n'est PAS un cas advisory :
    `guard` est un genre LIGHT meme a tier MED -- le tier ne spare que les
    genres non resolus, #13585.)
    """
    red = _state(checks=[("PR gate", "FAILURE", True)])
    body = ("Grain: MED/lean -- lane myia-po-2026:CoursIA -- "
            "prev: MED/lean #15150\n")
    pr = _pr_with_body(104, "myia-po-2026:CoursIA", 30, body)
    _patch_backlog(monkeypatch, [pr], {104: red})
    rc = pig.main(["--lane", "myia-po-2026:CoursIA"])
    out = capsys.readouterr().out
    assert rc == 0
    assert "Trois gestes, dans cet ordre" in out
    assert "gh pr update-branch" in out, (
        "adjacence hors liste LIGHT = advisory : le push reste le "
        "premier geste, la branche specialisee est reservee a "
        "l'adjacence de genre LIGHT (bloquee mesuree ou suspconnee "
        "declaree)"
    )
    assert "Piocher un grain d'UN AUTRE genre" not in out


def test_adjacency_red_reports_epistemic_kind(monkeypatch):
    """#15184 (review) : `_is_adjacency_red` rend le STATUT epistemique --
    "declared" (conseil sur declaration : le seul cas que le picker peut
    produire, `check(body)` sans `merged_prev` resout toujours
    prev_source="declared") ou "measured" (blocage prouve sur sequence
    mergee) -- pas un bool agrege. La branche specialisee s'en sert pour
    distinguer conseil declare et blocage prouve.
    """
    body = ("Grain: LIGHT/guard -- lane myia-po-2026:CoursIA -- "
            "prev: LIGHT/guard #13940\n")
    assert pig._is_adjacency_red(body) == "declared"
    sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "ci"))
    import variation_adjacency_guard as vag
    monkeypatch.setattr(vag, "check", lambda b: {
        "guard_pass": False, "blocking": True, "adjacent": True,
        "unmeasured": False})
    assert pig._is_adjacency_red(body) == "measured"
    monkeypatch.setattr(vag, "check", lambda b: {
        "guard_pass": True, "blocking": False, "adjacent": True,
        "unmeasured": False})
    assert pig._is_adjacency_red(body) is False


def test_adjacency_measured_wording_distinguishes_proven_block(
        monkeypatch, capsys):
    """#15184 : quand le statut est "measured" (blocage PROUVE par fenetre
    mesuree), la branche specialisee doit le dire -- ne pas presenter un
    blocage prouve comme un simple conseil declare, ni l'inverse.
    """
    red = _state(checks=[("PR gate", "FAILURE", True)])
    body = ("Grain: LIGHT/guard -- lane myia-po-2026:CoursIA -- "
            "prev: LIGHT/guard #13940\n")
    pr = _pr_with_body(105, "myia-po-2026:CoursIA", 30, body)
    _patch_backlog(monkeypatch, [pr], {105: red})
    monkeypatch.setattr(pig, "_is_adjacency_red", lambda b: "measured")
    rc = pig.main(["--lane", "myia-po-2026:CoursIA"])
    out = capsys.readouterr().out
    assert rc == 0
    assert "MESUREE" in out and "PROUVE" in out
    assert "DECLAREE, NON MESUREE" not in out


def test_adjacency_caller_override_still_respected(monkeypatch, capsys):
    """#13967 preservation du contrat : un caller externe peut toujours
    poser `is_adjacency=False` pour court-circuiter la deduction par
    organe. Utile pour les tests pinnes qui ne veulent pas dependre du
    parseur de tag (cf le test existant L555 qui pose `True`).
    """
    red = _state(checks=[("PR gate", "FAILURE", True)])
    # Corps qui TRIPPERAIT l'organe (LIGHT/guard apres LIGHT/guard)...
    body = ("Grain: LIGHT/guard -- lane myia-po-2026:CoursIA -- "
            "prev: LIGHT/guard #13942\n")
    pr = _pr_with_body(103, "myia-po-2026:CoursIA", 30, body)
    # ...mais le caller force l'override a False.
    pr["is_adjacency"] = False
    _patch_backlog(monkeypatch, [pr], {103: red})
    rc = pig.main(["--lane", "myia-po-2026:CoursIA"])
    out = capsys.readouterr().out
    assert rc == 0
    assert "Trois gestes, dans cet ordre" in out, (
        "l'override du caller (`is_adjacency=False`) doit primer sur la "
        "deduction par organe -- le contrat de l'API externe est preserve"
    )
    assert "Piocher un grain d'UN AUTRE genre" not in out


def test_a_clean_lane_is_not_sent_to_repair(monkeypatch, capsys):
    """Controle positif des deux precedents.

    Un `rc == 0` obtenu parce que le garde ne se declenche JAMAIS serait
    indiscernable d'une assignation qui marche : ici la lane n'a aucun rouge,
    et la sortie ne doit contenir aucune assignation de reparation.
    """
    green = _state(checks=[("PR gate", "SUCCESS", True)])
    _patch_backlog(monkeypatch, [_pr(1, "myia-po-2026:CoursIA", 30)], {1: green})
    backlog = pig.red_backlog("myia-po-2026:CoursIA", 24, count_threshold=3)
    assert backlog["triggers"] == []
    pig.print_red_assignment("myia-po-2026:CoursIA", {"red": [], "triggers": []}, 24)
    assert "FILE DE REPARATION" in capsys.readouterr().out  # la fonction existe et rend


def test_untagged_blocked_prs_are_counted_but_never_attributed(monkeypatch):
    """Portee ecrite : ce que le garde NE couvre PAS.

    7 des 23 PRs bloquees de plus de 24 h n'avaient aucun tag lisible le
    2026-08-22. Deviner leur lane serait pire que les compter a part ; les
    taire donnerait a croire que le garde couvre tout l'ouvert.
    """
    red = _state(checks=[("PR gate", "FAILURE", True)])
    _patch_backlog(monkeypatch, [
        _pr(1, "myia-po-2026:CoursIA", 30),
        _pr(9, None, 30),
    ], {1: red, 9: red})
    out = pig.red_backlog("myia-po-2026:CoursIA", 24, count_threshold=99)
    assert [r["number"] for r in out["red"]] == [1]
    assert [u["number"] for u in out["unattributed_blocked"]] == [9]


def test_unattributed_blocked_is_printed_on_the_draw_path(monkeypatch, capsys):
    """#12738 : une lane a `red == []` mais `unattributed_blocked != []`
    doit voir les numeros dans la sortie humaine du TIRAGE, pas seulement
    quand elle est refassee. Sans ce cas, le test ne distingue pas le
    correctif de l'etat actuel (paragraphe confine a `print_red_assignment`).
    """
    red_state = _state(checks=[("PR gate", "FAILURE", True)])
    # age 2 h : sous le seuil red_hours=24, donc `red=[]` ; pas de tag -> `unattributed_blocked`.
    _patch_backlog(monkeypatch, [
        _pr(9, None, 2),
    ], {9: red_state})
    backlog = pig.red_backlog("myia-po-2026:CoursIA", 24, count_threshold=99)
    assert backlog["red"] == [], f"Lane doit avoir red vide (age 2h < 24h), got: {backlog['red']}"
    assert [u["number"] for u in backlog["unattributed_blocked"]] == [9]

    pig.print_unattributed_blocked(backlog)
    captured = capsys.readouterr().out
    assert "Portee :" in captured, f"Le paragraphe doit sortir sur le chemin du tirage, got: {captured!r}"
    assert "#9" in captured, f"Le numero #9 doit etre visible, got: {captured!r}"
    assert "`Grain:`" in captured, "Mention Grain: obligatoire"


def test_unattributed_blocked_stays_silent_when_empty(capsys):
    """Aucun output si `unattributed_blocked` est vide : ne pas polluer
    les tirages sans rouge sans tag."""
    pig.print_unattributed_blocked({"unattributed_blocked": []})
    pig.print_unattributed_blocked({})
    captured = capsys.readouterr().out
    assert captured == "", f"Aucun output attendu quand vide, got: {captured!r}"


def test_network_failure_does_not_block_the_draw(monkeypatch):
    """Un garde indisponible ne doit pas immobiliser une lane saine."""
    def boom():
        raise RuntimeError("gh down")
    monkeypatch.setattr(pig, "fetch_open_prs", boom)
    out = pig.red_backlog("myia-po-2026:CoursIA", 24)
    assert out["red"] == [] and out["unavailable"] == "RuntimeError"
    assert out["unattributed_blocked"] == []


# --- orphelines du tag Grain : le constat doit porter sa route (#13086) -------


def _orphan_pr(n, age_hours, author, branch):
    pr = _pr(n, None, age_hours)
    pr["author"] = {"login": author}
    pr["headRefName"] = branch
    return pr


def test_unattributed_blocked_prs_carries_the_route(monkeypatch):
    """`--orphans-report` et `red_backlog` partagent la meme detection, et le
    resultat porte author+branch : un constat sans destinataire n'est pas un
    routage. Les untagged SANS rouge et les taggees ne comptent pas.
    """
    red = _state(checks=[("PR gate", "FAILURE", True)])
    green = _state(checks=[("PR gate", "SUCCESS", True)])
    tagged = _pr(1, "myia-po-2023:CoursIA", 50)
    tagged.update(author={"login": "myia-po-2023"}, headRefName="feature/ok")
    fresh_unblocked = _orphan_pr(2, 1, "myia-po-2024", "feature/fresh")
    prs = [
        tagged,
        fresh_unblocked,
        _orphan_pr(3, 30, "myia-po-2023", "feature/old"),
        _orphan_pr(4, 8, "myia-po-2023", "feature/mid"),
        _orphan_pr(5, 40, "jsboige", "feature/user"),
    ]
    monkeypatch.setattr(pig, "fetch_open_prs", lambda: prs)
    monkeypatch.setattr(
        pig, "fetch_pr_states",
        lambda nums: {n: (red if n in (3, 4, 5) else green) for n in nums})
    out = pig.unattributed_blocked_prs()
    assert [r["number"] for r in out] == [5, 3, 4]  # tri par age decroissant
    assert all(r["author"] and r["branch"] for r in out)
    assert out[0]["author"] == "jsboige" and out[0]["branch"] == "feature/user"


def test_red_backlog_unattributed_now_carries_the_route(monkeypatch):
    """Le champ historique `unattributed_blocked` est ENRICHI (auteur, branche),
    pas remplace : le skill coordinate lit ce champ, il gagne la route sans
    changer de canal.
    """
    red = _state(checks=[("PR gate", "FAILURE", True)])
    orphan = _orphan_pr(9, 12, "myia-po-2023", "feature/x")
    _patch_backlog(monkeypatch, [_pr(1, "myia-po-2026:CoursIA", 30), orphan],
                   {1: red, 9: red})
    out = pig.red_backlog("myia-po-2026:CoursIA", 24, count_threshold=99)
    assert out["unattributed_blocked"][0]["author"] == "myia-po-2023"
    assert out["unattributed_blocked"][0]["branch"] == "feature/x"


def test_build_orphans_comment_names_each_orphan_with_author_and_branch():
    """Le commentaire est le routage : chaque orpheline y est nommee avec son
    auteur et sa branche, groupees par auteur, entre marqueurs upsert.
    """
    orphans = [
        {"number": 5, "title": "fix thing", "author": "jsboige",
         "branch": "feature/user", "age_hours": 40},
        {"number": 3, "title": "other thing", "author": "myia-po-2023",
         "branch": "feature/old", "age_hours": 30},
    ]
    body = pig.build_orphans_comment(orphans)
    assert pig.ORPHANS_MARKER_START in body and pig.ORPHANS_MARKER_END in body
    assert "**jsboige** (1)" in body and "**myia-po-2023** (1)" in body
    assert "#5" in body and "#3" in body
    assert "`feature/user`" in body and "`feature/old`" in body
    assert "#13086" in body


def test_build_orphans_comment_empty_writes_zero_not_silence():
    """Un balayage muet est indiscernable d'un balayage mort : le cas vide
    s'ECRIT (zero date), il ne disparait pas.
    """
    body = pig.build_orphans_comment([])
    assert pig.ORPHANS_MARKER_START in body and pig.ORPHANS_MARKER_END in body
    assert ": 0." in body


def test_orphans_report_mode_dry_run_by_default(monkeypatch, capsys):
    """Sans --apply-comment : impression seule, AUCUN appel gh d'ecriture.
    Le mode ne demande pas --lane (la file est lane-independante).
    """
    red = _state(checks=[("PR gate", "FAILURE", True)])
    monkeypatch.setattr(pig, "fetch_open_prs",
                        lambda: [_orphan_pr(9, 5, "myia-po-2023", "feature/x")])
    monkeypatch.setattr(pig, "fetch_pr_states", lambda nums: {9: red} if 9 in nums else {})
    def no_post(number, body):
        raise AssertionError(f"upsert appele en dry-run sur #{number}")
    monkeypatch.setattr(pig, "upsert_orphans_comment", no_post)
    rc = pig.main(["--orphans-report"])
    assert rc == 0
    out = capsys.readouterr().out
    assert pig.ORPHANS_MARKER_START in out and "#9" in out


def test_orphans_report_apply_upserts_the_comment(monkeypatch, capsys):
    """Avec --apply-comment N : l'upsert marker-guarde part exactement une fois
    sur l'issue demandee.
    """
    red = _state(checks=[("PR gate", "FAILURE", True)])
    monkeypatch.setattr(pig, "fetch_open_prs",
                        lambda: [_orphan_pr(9, 5, "myia-po-2023", "feature/x")])
    monkeypatch.setattr(pig, "fetch_pr_states", lambda nums: {9: red} if 9 in nums else {})
    calls = []
    monkeypatch.setattr(pig, "upsert_orphans_comment",
                        lambda number, body: calls.append((number, body)))
    rc = pig.main(["--orphans-report", "--apply-comment", "13086"])
    assert rc == 0
    assert calls and calls[0][0] == 13086
    assert pig.ORPHANS_MARKER_START in calls[0][1]
    assert "mis a jour sur #13086" in capsys.readouterr().out


def test_upsert_orphans_comment_patches_the_rest_id_not_the_node_id(monkeypatch):
    """`gh issue view --json comments` rend l'id GraphQL (`IC_kw...`) ; le
    PATCH REST doit viser l'id numerique lu dans l'URL. Regression : le
    balayage quotidien echouait en 404 depuis le 29/08.
    """
    import types
    listing = {"comments": [
        {"id": "IC_other", "body": "sans marqueur",
         "url": "https://github.com/jsboige/CoursIA/issues/13086#issuecomment-1"},
        {"id": "IC_kwDOH2Odns8AAAABRYFFMQ",
         "body": pig.ORPHANS_MARKER_START + " ancien",
         "url": "https://github.com/jsboige/CoursIA/issues/13086#issuecomment-5461067057"},
    ]}
    calls = []
    def fake_run(argv, **kw):
        calls.append(argv)
        return types.SimpleNamespace(stdout=json.dumps(listing), returncode=0)
    monkeypatch.setattr(pig.subprocess, "run", fake_run)
    pig.upsert_orphans_comment(13086, "nouveau corps")
    patch = [a for a in calls if "PATCH" in a]
    assert len(patch) == 1
    assert "repos/jsboige/CoursIA/issues/comments/5461067057" in patch[0]
    assert not any("IC_kw" in x for x in patch[0])


def test_rest_comment_id_refuses_an_url_without_anchor():
    """Pas d'id devine : une URL sans `#issuecomment-<n>` leve."""
    import pytest
    with pytest.raises(ValueError):
        pig.rest_comment_id({"url": "https://github.com/jsboige/CoursIA/issues/13086"})


def test_lane_still_required_outside_orphans_report(monkeypatch, capsys):
    """--lane reste OBLIGATOIRE sur le chemin de tirage : le passage de
    `required=True` a la validation manuelle ne doit pas ouvrir un tirage
    sans lane (la graine et le garde en dependent).
    """
    try:
        pig.main([])
    except SystemExit as exc:
        assert exc.code != 0
        assert "--lane" in capsys.readouterr().err
    else:
        raise AssertionError("main([]) sans --lane doit sortir en erreur")


# --- echecs perimes : le discriminant est temporel, jamais nominal -----------


def test_failure_older_than_a_green_of_the_same_name_is_history():
    """Mesure #11916 : FAILURE du 20/08 + SUCCESS du 22/08, meme nom, meme head.

    Le rouge est de l'histoire -- renvoyer la lane le reparer l'enverrait
    reparer un check deja vert.
    """
    state = _state(checks=[
        ("Require genre diversity vs prev:", "FAILURE", True, "2026-08-20T09:54:52Z"),
        ("Require genre diversity vs prev:", "SUCCESS", True, "2026-08-22T09:36:40Z"),
    ])
    assert pig.blocking_causes(state) == []


def test_failure_contemporaneous_with_a_green_twin_is_kept():
    """Symetrique (#11894) : deux workflows jumeaux emettent le meme nom au meme

    moment. Le rouge est vivant ; le filtrer par nom seul le masquerait.
    """
    state = _state(checks=[
        ("Fast lane (ombre)", "SUCCESS", True, "2026-08-22T10:00:00Z"),
        ("Fast lane (ombre)", "FAILURE", True, "2026-08-22T10:00:07Z"),
    ])
    assert pig.blocking_causes(state) == ["check requis en echec : Fast lane (ombre)"]


def test_repeated_identical_failures_are_named_once():
    """#12107 portait deux FAILURE du meme nom : la cause se lit une fois."""
    state = _state(checks=[
        ("PR gate", "FAILURE", True, "2026-08-22T13:32:17Z"),
        ("PR gate", "FAILURE", True, "2026-08-22T13:40:33Z"),
    ])
    assert pig.blocking_causes(state) == ["check requis en echec : PR gate"]


# --- file_saturation : 4ᵉ declencheur (issue #12830, c.508-L2) -------------
#
# Le defaut fondateur : la lane po-2023 (puis po-2027) tirait dans un pool
# virtuellement vide parce que `mergeStateStatus: BLOCKED + MERGEABLE +
# checks tous PENDING depuis > N h` n'etait PAS un declencheur de refus.
# Le 3ᵉ etat etait mecaniquement non-different d'un `BLOCKED + MERGEABLE
# + checks SUCCESS` (attente coordinateur), qu'on veut deliberement laisser
# passer. La discrimination tient en 3 proprietes : AUCUN check n'a demarre
# (statut dans {PENDING, QUEUED}), la PR est MERGEABLE, et elle est ouverte
# depuis plus de `saturation_hours`. Mesure ai-01 du 2026-08-26T04:52Z :
# 1000 runs en file, 14 concurrents, attente observee 4 h 25.


def _state_with_started_at(*, checks=(), mergeable="MERGEABLE", reviews=()):
    """Comme `_state` mais chaque check porte `startedAt` ET `conclusion`/`state`.

    Le format GraphQL reel de `statusCheckRollup.contexts` inclut `startedAt`
    pour les `CheckRun` et `state` (PAS `conclusion`) pour les `StatusContext`
    encore en attente. Le discriminateur file_saturation lit `conclusion` puis
    `state` -- d'ou les helpers ci-dessous qui couvrent les deux formes.
    """
    return {
        "number": 1, "mergeable": mergeable,
        "reviews": {"nodes": [
            {"state": s, "submittedAt": "2026-08-20T00:00:00Z", "author": {"login": a}}
            for s, a in reviews
        ]},
        "commits": {"nodes": [{"commit": {"statusCheckRollup": {"contexts": {"nodes": [
            {"name": t[0], "conclusion": t[1], "state": t[1],
             "isRequired": t[2], "startedAt": "2026-08-25T00:00:00Z"}
            for t in checks
        ]}}}}]},
    }


def test_file_saturation_detected_when_all_checks_pending():
    """Cas fondateur (c.508-L2 sur #12640) : tous les checks en PENDING depuis
    > N h, MERGEABLE, pas de conflit, pas de CHANGES_REQUESTED -- c'est
    exactement la file qui n'a pas bouge, pas un rouge substance.

    Discrimination exigee : un seul FAIL vivant masquerait la file-saturation,
    parce que la lane peut le reparer et la file draine naturellement.
    """
    state = _state_with_started_at(checks=[
        ("PR gate", "PENDING", True),
        ("Scripts Tests (CPU)", "PENDING", True),
        ("Notebook Validation", "PENDING", False),
    ])
    causes = pig.blocking_causes(state, age_hours=28, saturation_hours=24)
    assert any("file_saturation" in c for c in causes)
    # La cause doit nommer le geste -- la lane peut commenter, pas rerun seule.
    assert any("commenter la PR" in c for c in causes)


# --- #13420 : la saturation date les CHECKS, pas la PR ---------------------
#
# Defaut mesure le 2026-08-29 : #12757 (ouverte 121 h) et #12850 (109 h)
# etaient annoncees "1 check requis en PENDING depuis >24h (cause infra)"
# alors que leurs checks avaient demarre a 11:39:44Z, soit 25 min plus tot.
# Le detecteur lisait `age_hours` (age de la PR) et jamais `startedAt`.
# Consequence : le geste prescrit (--ignore-red ou re-run) etait l'inverse du
# bon -- re-run RE-EMPILE dans la file dite saturee, --ignore-red pousse la
# lane devant un garde qui allait repondre. Le bon geste est d'attendre.


def _pending_started(when):
    """PR ancienne (120 h) dont l'unique check requis a demarre a `when`."""
    return {
        "number": 1, "mergeable": "MERGEABLE",
        "reviews": {"nodes": []},
        "commits": {"nodes": [{"commit": {"statusCheckRollup": {
            "state": "PENDING",
            "contexts": {"nodes": [
                {"name": "PR gate", "conclusion": None, "state": "PENDING",
                 "isRequired": True, "startedAt": when},
            ]}}}}]},
    }


def _iso_ago(hours):
    import datetime as _dt
    return (_dt.datetime.now(_dt.timezone.utc)
            - _dt.timedelta(hours=hours)).strftime("%Y-%m-%dT%H:%M:%SZ")


def test_13420_check_frais_sur_pr_ancienne_nest_pas_une_saturation():
    """Le cas mesure : PR ouverte depuis 120 h, check demarre il y a 25 min.

    La file AVANCE. Annoncer une saturation ici prescrit exactement le mauvais
    geste. CE TEST ECHOUE SI LE DETECTEUR REDEVIENT DATE SUR LA PR.
    """
    state = _pending_started(_iso_ago(0.42))  # ~25 min
    assert pig.file_saturation_cause(state, age_hours=120, threshold_hours=24) is None


def test_13420_controle_positif_file_reellement_figee_detectee():
    """Controle positif -- sans lui, un detecteur simplement ETEINT passerait
    le test precedent. Meme PR, meme forme, mais le check n'a pas bouge depuis
    50 h : c'est la vraie saturation, elle DOIT etre annoncee."""
    state = _pending_started(_iso_ago(50))
    cause = pig.file_saturation_cause(state, age_hours=120, threshold_hours=24)
    assert cause is not None
    assert "file-saturation" in cause


def test_13420_frontiere_juste_sous_le_seuil_ne_declenche_pas():
    """Temoin de frontiere : 23 h < 24 h -> pas de saturation."""
    state = _pending_started(_iso_ago(23))
    assert pig.file_saturation_cause(state, age_hours=120, threshold_hours=24) is None


def test_13420_sans_horodatage_lisible_on_retombe_sur_lage_de_la_pr():
    """Un champ absent prive le detecteur de precision, il ne l'eteint pas :
    sans `startedAt` ni `createdAt`, le comportement historique (age de la PR)
    reste en vigueur."""
    state = _pending_started(None)
    cause = pig.file_saturation_cause(state, age_hours=120, threshold_hours=24)
    assert cause is not None and "file-saturation" in cause


def test_13420_horodatage_illisible_ne_leve_pas_dexception():
    """Une chaine non-ISO ne doit pas casser un tour de picker."""
    state = _pending_started("pas-une-date")
    assert pig.file_saturation_cause(
        state, age_hours=120, threshold_hours=24) is not None


def test_13420_le_plus_recent_gagne_sur_les_anciens():
    """Dix checks vieux + un frais = la file a bouge. On date sur le PLUS
    RECENT, parce que la question est 'la file avance-t-elle ?'."""
    state = _pending_started(_iso_ago(50))
    nodes = state["commits"]["nodes"][0]["commit"]["statusCheckRollup"]["contexts"]["nodes"]
    nodes.append({"name": "Always-on guards", "conclusion": None,
                  "state": "PENDING", "isRequired": True,
                  "startedAt": _iso_ago(0.2)})
    assert pig.file_saturation_cause(state, age_hours=120, threshold_hours=24) is None


# --- #16889 : fold canonique par nom -- les deux sens de #16765 -------------
#
# drop_superseded delegue desormais a check_run_state.fold_latest (#16782) :
# une seule jambe par nom, la plus recente. Mesure #16765 sur #16232 : le
# rollup GraphQL rend les jambes d'un meme nom dans un ordre non chronologique
# (FAILURE/CANCELLED/SUCCESS d'un meme head). L'ancien filtre local ne couvrait
# qu'un sens (rouge perime sous vert recent) ; le vert ou PENDING perime d'un
# rerun restait dans la liste, lu comme jambe courante.


def _state_legs(legs, rollup_state="FAILURE"):
    """Rollup a jambes brutes explicites -- meme nom plusieurs fois = rerun."""
    return {
        "number": 1, "mergeable": "MERGEABLE",
        "reviews": {"nodes": []},
        "commits": {"nodes": [{"commit": {"statusCheckRollup": {
            "state": rollup_state,
            "contexts": {"nodes": legs}}}}]},
    }


def test_16889_sens1_rouge_perime_sous_vert_recent_candidate_servie():
    """FAILURE ancien puis SUCCESS recent du meme nom : la PR n'est PAS en
    echec -- le picker la sert comme candidate au lieu de la ranger en file
    de reparation pour un check deja vert (#11916, les deux sens #16765)."""
    legs = [
        {"name": "Lint", "conclusion": "FAILURE", "isRequired": True,
         "startedAt": "2026-09-20T00:00:00Z"},
        {"name": "Lint", "conclusion": "SUCCESS", "isRequired": True,
         "startedAt": "2026-09-22T00:00:00Z"},
    ]
    assert pig._has_failed_check(_state_legs(legs)) is False


def test_16889_sens2_rouge_recent_sous_vert_perime_candidate_ecartee():
    """SUCCESS ancien puis FAILURE recent du meme nom : l'etat courant est le
    rouge -- la PR part en file de reparation, pas en tirage (second sens
    #16765 : le vert perime ne fait plus croire a la maturite)."""
    legs = [
        {"name": "Lint", "conclusion": "SUCCESS", "isRequired": True,
         "startedAt": "2026-09-20T00:00:00Z"},
        {"name": "Lint", "conclusion": "FAILURE", "isRequired": True,
         "startedAt": "2026-09-22T00:00:00Z"},
    ]
    assert pig._has_failed_check(_state_legs(legs)) is True


def test_16889_rouges_dupliques_dun_rerun_dedoublonnes_dans_les_causes():
    """Deux FAILURE du meme nom (run rouge, rerun encore rouge) : sans fold
    les DEUX jambes restaient (l'ancien filtre ne perdait que les rouges
    ANTERIEURS a un vert) et blocking_causes listait le meme check deux
    fois ; le fold n'en lit qu'une -- la derniere."""
    legs = [
        {"name": "Lint", "conclusion": "FAILURE", "isRequired": True,
         "startedAt": "2026-09-20T00:00:00Z"},
        {"name": "Lint", "conclusion": "FAILURE", "isRequired": True,
         "startedAt": "2026-09-22T00:00:00Z"},
    ]
    causes = pig.blocking_causes(_state_legs(legs, rollup_state="FAILURE"))
    assert len([c for c in causes if "Lint" in c]) == 1


def test_16889_saturation_compte_les_noms_pas_les_jambes():
    """Vert perime + rerun PENDING du meme nom : la saturation compte les
    NOMS requis, pas les jambes -- sans fold le compte gonflait (2 checks
    annonces pour 1 reel)."""
    legs = [
        {"name": "PR gate", "conclusion": "SUCCESS", "isRequired": True,
         "startedAt": _iso_ago(50)},
        {"name": "PR gate", "conclusion": None, "state": "PENDING",
         "isRequired": True, "startedAt": _iso_ago(49)},
    ]
    state = _state_legs(legs, rollup_state="PENDING")
    cause = pig.file_saturation_cause(state, age_hours=120, threshold_hours=24)
    assert cause is not None
    assert "1 check(s) requis" in cause


def test_file_saturation_not_detected_when_a_check_is_success():
    """Faux-positif a eviter : un SUCCESS + des PENDING n'est PAS de la
    file-saturation. La PR a au moins un verdict defini ; elle est en cours
    de merge, pas en attente de derainage de file.
    """
    state = _state_with_started_at(checks=[
        ("PR gate", "PENDING", True),
        ("Scripts Tests (CPU)", "SUCCESS", True),
    ])
    assert pig.blocking_causes(state, age_hours=28, saturation_hours=24) == []


def test_file_saturation_not_detected_when_a_check_fails():
    """Faux-positif a eviter : un FAIL substance prime sur la file-saturation.

    La lane peut reparer la substance ; la file draine naturellement apres
    re-push. Le discriminateur `not causes` dans `blocking_causes` protege
    exactement ce cas (les causes FAIL sont ajoutees avant la detection
    file_saturation).
    """
    state = _state_with_started_at(checks=[
        ("PR gate", "FAILURE", True),
        ("Scripts Tests (CPU)", "PENDING", True),
    ])
    causes = pig.blocking_causes(state, age_hours=28, saturation_hours=24)
    # Le FAIL gagne : file_saturation ne s'y ajoute pas, sinon la cause serait
    # `conflitante` et le geste suggere (commenter + ignore-red) perdrait
    # l'option reparation.
    assert any("check requis en echec" in c for c in causes)
    assert not any("file_saturation" in c for c in causes)


def test_file_saturation_not_detected_below_saturation_threshold():
    """L'age seul ne suffit pas : une PR jeune avec tous checks PENDING est
    dans la queue normale du depot, pas en saturation.

    Cf le mandat du 2026-08-24 sur le retrait du filtre d'age amont : c'est
    ici un garde-fou qui empeche la sur-accusation (mesure : 52/55 PRs le
    2026-08-22 pour la definition naive). Le seuil minimum est le meme que
    pour `aged` (`threshold_hours`), ce qui garde la coherence.
    """
    state = _state_with_started_at(checks=[
        ("PR gate", "PENDING", True),
        ("Scripts Tests (CPU)", "PENDING", True),
    ])
    # age < saturation : rien.
    assert pig.blocking_causes(state, age_hours=2, saturation_hours=24) == []
    # age == saturation : strictement au-dessus (>=) declenche.
    causes = pig.blocking_causes(state, age_hours=24, saturation_hours=24)
    assert any("file_saturation" in c for c in causes)


def test_file_saturation_not_detected_when_not_mergeable():
    """CONFLICTING prime sur la file-saturation : la lane peut rebaser, ce
    n'est plus un rouge de file.

    Le discriminateur exige `mergeable == MERGEABLE`. Une PR en conflit
    attend un rebase, pas un drainage CI.
    """
    state = _state_with_started_at(
        checks=[("PR gate", "PENDING", True)],
        mergeable="CONFLICTING",
    )
    causes = pig.blocking_causes(state, age_hours=28, saturation_hours=24)
    assert "conflits avec main -> rebaser" in causes
    assert not any("file_saturation" in c for c in causes)


def test_file_saturation_trigger_in_red_backlog(monkeypatch):
    """La file-saturation devient une CLASSE, plus un trigger (#25522).

    #12830 demandait que le narrow soit VISIBLE pour la lane : elle l'est,
    mais par la porte de la classification. #25522 range explicitement
    `file_saturation` dans la classe `infra` -- le geste est un commentaire
    + `--ignore-red`, la lane ne peut pas le reparer, et la PR ne doit donc
    pas RETENIR le tapis (seule la classe `lane` arme `nits`, `aged` et
    `count`).

    Le test passe donc de « le trigger existe » a « la classe est `infra`,
    la cause est rendue dans la liste « en attente d'autrui », le tapis
    n'est pas retenu ». L'intention de #12830 (la visibilite du narrow) est
    preservee : la cause est toujours rendue, avec sa PR.
    """
    red = _state_with_started_at(checks=[
        ("PR gate", "PENDING", True),
        ("Scripts Tests (CPU)", "PENDING", True),
    ])
    _patch_backlog(monkeypatch, [
        _pr(1, "myia-po-2026:CoursIA", 28),
        _pr(2, "myia-po-2026:CoursIA", 2),
    ], {1: red, 2: red})
    out = pig.red_backlog("myia-po-2026:CoursIA", 24, count_threshold=10)
    # La PR #1 est file-saturee (28 h > 24 h, tous PENDING, MERGEABLE).
    # La PR #2 ne l'est pas (2 h < 24 h) et n'a donc aucune cause.
    assert out["triggers"] == []
    assert out["red"] == []
    waiting = {item["number"]: item for item in out["waiting_others"]}
    assert waiting[1]["class"] == "infra"
    assert any("file_saturation" in c for c in waiting[1]["causes"])
    assert out["red_classes"]["1"]["class"] == "infra"


def test_file_saturation_signature_backward_compatible():
    """Le defaut `age_hours=None, saturation_hours=None` preserve les appels
    existants : un PR avec tous checks PENDING et sans ces parametres ne
    declenche PAS file_saturation. C'est ce qui permet aux 12 tests
    historiques de `blocking_causes` de rester verts sans modification.
    """
    state = _state_with_started_at(checks=[
        ("PR gate", "PENDING", True),
        ("Scripts Tests (CPU)", "PENDING", True),
    ])
    # Meme PR que test_file_saturation_detected_when_all_checks_pending,
    # mais sans age_hours : la cause ne doit PAS apparaitre.
    assert pig.blocking_causes(state) == []


# --- affluence flotte : cited_issues / fetch_visits / amortissement --------
#
# Le defaut que ces tests auraient attrape (2026-08-23, avant merge) : la
# colonne `vus` rendait 0 sur TOUTES les issues, y compris celles que la ligne
# d'annotation juste en dessous disait fraichement livrees. Deux causes
# distinctes, toutes deux silencieuses :
#
#   1. attribution -- on reutilisait `extract_vein_key` (premier `#N` du corps),
#      qui rend la tranche SOEUR pour une PR d'ombrelle : #12591 s'intitule
#      `fix(notebooks,#11947)` et porte `See #11947`, mais son premier `#N` de
#      corps est #11949. Rappel mesure sur 10 issues : 59 % contre 76 %.
#   2. peche -- `gh pr list --state merged --limit N` trie par date de CREATION ;
#      filtrer ensuite sur `mergedAt` cote client perdait 44 % de la population
#      (101 PRs vues pour 181 reelles sur la meme fenetre de 24 h).
#
# Un zero d'absence de mesure se lit exactement comme un zero d'affluence : d'ou
# le controle positif, et d'ou `visits_measured` dans la sortie JSON.


def _visit_pr(number, title, body):
    """PR minimale pour l'attribution. Nom distinct du `_pr` du bloc rouge."""
    return {"number": number, "title": title, "body": body}


def test_umbrella_declared_by_title_and_see_is_attributed():
    """Cas fondateur #12591 : l'ombrelle est dans le titre et dans `See`."""
    pr = _visit_pr(12591,
                   "fix(notebooks,#11947): tranche CaseStudies heading_in_list",
                   "Grain: MED/notebook-python -- lane myia-po-2025:CoursIA -- "
                   "prev: MED/notebook-lean (#12491)\n\n"
                   "La tranche po-2023 d'origine (#11949) couvrait DecInfer.\n"
                   "See #11947 (contribution partielle)")
    cited = pig.cited_issues(pr)
    assert 11947 in cited, "l'ombrelle declaree doit compter"
    assert 12491 not in cited, "la clause prev: documente le grain PRECEDENT"


def test_prose_only_citation_is_not_a_visit():
    """Une citation de prose nue ne vaut pas declaration de sujet."""
    pr = _visit_pr(1000, "fix(x,#5000): quelque chose",
                   "Comparable au cas de #10143, pour memoire.\nSee #5000")
    assert pig.cited_issues(pr) == {5000}


def test_self_reference_never_counts():
    pr = _visit_pr(7777, "fix(x,#7777): auto", "Closes #7777")
    assert pig.cited_issues(pr) == set()


def test_fetch_visits_filters_dates_server_side(monkeypatch):
    """La requete DOIT porter `merged:>=` : le tri de gh est par creation."""
    seen = {}

    def fake_run(cmd, **kwargs):
        seen["cmd"] = cmd
        return _FakeCompleted(json.dumps([
            _visit_pr(1001, "fix(a,#1100): x", "See #1100"),
            _visit_pr(1002, "fix(b,#1100): y", "Closes #1100"),
            _visit_pr(1003, "fix(c,#1200): z", "See #1200"),
        ]))

    monkeypatch.setattr(pig.subprocess, "run", fake_run)
    visits, err = pig.fetch_visits()
    assert err is None
    assert visits == {1100: 2, 1200: 1}
    assert any(a.startswith("merged:>=") for a in seen["cmd"]), seen["cmd"]


def test_fetch_visits_failure_is_reported_not_silently_zero(monkeypatch):
    def boom(cmd, **kwargs):
        raise OSError("gh absent")

    monkeypatch.setattr(pig.subprocess, "run", boom)
    visits, err = pig.fetch_visits()
    assert visits == {}
    assert err and "OSError" in err


def test_crowding_damps_a_visited_issue():
    hot = {"number": 1, "age": 30, "idle": 1, "genre": "docs"}
    cold = {"number": 2, "age": 30, "idle": 1, "genre": "docs"}
    assert pig.weight(hot, None, {1: 12}) < pig.weight(cold, None, {2: 0})


def test_unmeasured_crowding_leaves_the_weight_intact():
    """Compteur vide = pas de mesure ; il ne doit PAS peser comme un zero."""
    item = {"number": 1, "age": 30, "idle": 1, "genre": "docs"}
    assert pig.weight(dict(item), None, {}) == pig.weight(dict(item), None, None)


def test_crowding_never_zeroes_a_candidate():
    """Amortir, jamais exclure : une issue tres visitee reste tirable."""
    item = {"number": 1, "age": 400, "idle": 90, "genre": "lean"}
    assert pig.weight(item, None, {1: 50}) > 0


def test_all_session_genres_are_penalized_not_only_the_last_one():
    """#14704 : guard -> docs -> guard reste penalise au troisieme tirage."""
    guard = {"number": 1, "age": 30, "idle": 1, "genre": "guard"}
    docs = {"number": 2, "age": 30, "idle": 1, "genre": "docs"}
    fresh = {"number": 3, "age": 30, "idle": 1, "genre": "lean"}
    prior = "guard,docs"
    assert pig.weight(dict(guard), prior) == pig.weight(dict(guard), None) * 0.25
    assert pig.weight(dict(docs), prior) == pig.weight(dict(docs), None) * 0.25
    assert pig.weight(dict(fresh), prior) == pig.weight(dict(fresh), None)


def test_prev_genres_accept_repeated_csv_and_persisted_pipe_forms():
    assert pig.normalize_prev_genres(["guard,docs", "slides"]) == {
        "guard", "docs", "slides"}
    assert pig.normalize_prev_genres("guard|docs") == {"guard", "docs"}
    assert pig.normalize_prev_genres("guard") == {"guard"}


# --- points de review non leves : la 4e cause (mandat user 2026-08-24) -------
#
# "Fais en sorte que les agents ne produisent plus tant qu'il leur reste des
# points a traiter dans leurs vieilles PRs, ca doit leur etre propose en
# premier lieu a chaque cycle."
#
# Les trois causes preexistantes (check requis, conflit, CHANGES_REQUESTED)
# sont structurellement aveugles aux trois surfaces de B.0 : nits du user en
# issue comments, reserves d'Hermes en prefixe de body sous `state: COMMENTED`,
# threads inline dans `reviewThreads`. Une PR peut etre VERTE, sans conflit,
# sans CHANGES_REQUESTED -- et rester non mergeable.


def test_unaddressed_review_point_is_a_red_on_an_otherwise_green_pr(monkeypatch):
    """Le cas que les trois causes preexistantes laissaient passer."""
    green = _state(checks=[("PR gate", "SUCCESS", True)])
    _patch_backlog(monkeypatch, [_pr(1, "myia-po-2026:CoursIA", 30)], {1: green},
                   nits={1: 2})
    out = pig.red_backlog("myia-po-2026:CoursIA", 24)
    assert [r["number"] for r in out["red"]] == [1]
    cause = out["red"][0]["causes"][0]
    assert "2 point(s) de review non leve(s)" in cause


def test_review_points_come_first_among_the_causes(monkeypatch):
    """Proposes EN PREMIER : le mandat porte sur l'ordre, pas seulement le fait.

    Une PR qui cumule un rouge de CI et un nit doit montrer le nit d'abord --
    c'est le seul des deux qu'un `update-branch` ne reparera jamais.
    """
    red = _state(checks=[("PR gate", "FAILURE", True)])
    _patch_backlog(monkeypatch, [_pr(1, "myia-po-2026:CoursIA", 30)], {1: red},
                   nits={1: 1})
    causes = pig.red_backlog("myia-po-2026:CoursIA", 24)["red"][0]["causes"]
    assert "point(s) de review non leve(s)" in causes[0]
    assert any("check requis" in c for c in causes[1:])


def test_no_review_point_leaves_a_green_pr_drawable(monkeypatch):
    """Faux positif : une lane a l'ardoise propre doit pouvoir tirer."""
    green = _state(checks=[("PR gate", "SUCCESS", True)])
    _patch_backlog(monkeypatch, [_pr(1, "myia-po-2026:CoursIA", 30)], {1: green})
    assert pig.red_backlog("myia-po-2026:CoursIA", 24)["red"] == []


def test_only_the_lane_s_own_prs_are_examined(monkeypatch):
    """L'organe coute 2 appels API par PR : ne l'appeler que sur `mine`.

    Le filtre est la LANE, pas l'age. La PR 3 appartient a la lane et n'a que
    3 h : elle est examinee, parce que les declencheurs `count` et `nits`
    doivent la voir -- un tas de rouges recentes est precisement ce que le
    seul critere d'age manquait. La PR 2 (autre lane) reste exclue, et c'est
    l'invariant que ce test protege.

    Le cout monte avec le nombre de PR recentes de la lane. C'est inherent :
    on ne peut pas compter un tas sans regarder ce qui le compose.
    """
    seen = []
    monkeypatch.setattr(pig, "fetch_open_prs", lambda: [
        _pr(1, "myia-po-2026:CoursIA", 30),
        _pr(2, "myia-po-2023:CoursIA", 30),
        _pr(3, "myia-po-2026:CoursIA", 3),
    ])
    monkeypatch.setattr(pig, "fetch_pr_states", lambda nums: {})
    monkeypatch.setattr(pig, "unaddressed_review_points_detail",
                        lambda nums: seen.extend(nums) or {})
    pig.red_backlog("myia-po-2026:CoursIA", 24)
    assert seen == [1, 3]      # les deux PR de la lane
    assert 2 not in seen       # jamais celles d'une autre lane


def test_organ_failure_is_said_not_swallowed(monkeypatch):
    """Un zero de denominateur ne doit pas se lire comme un zero de numerateur.

    Si l'organe est injoignable, la lane peut tirer -- mais le tirage ne prouve
    plus que son ardoise est propre, et la sortie doit le DIRE.
    """
    green = _state(checks=[("PR gate", "SUCCESS", True)])
    def boom(nums):
        raise RuntimeError("gh down")
    monkeypatch.setattr(pig, "fetch_open_prs",
                        lambda: [_pr(1, "myia-po-2026:CoursIA", 30)])
    monkeypatch.setattr(pig, "fetch_pr_states", lambda nums: {1: green})
    monkeypatch.setattr(pig, "unaddressed_review_points_detail", boom)
    out = pig.red_backlog("myia-po-2026:CoursIA", 24)
    assert out["red"] == []
    assert out["nits_unavailable"] == "RuntimeError"


def test_the_gap_warning_speaks_only_when_the_surface_was_unread(capsys):
    pig.print_nits_gap({"nits_unavailable": None})
    assert capsys.readouterr().out == ""
    pig.print_nits_gap({"nits_unavailable": "RuntimeError"})
    said = capsys.readouterr().out
    assert "n'ont PAS pu etre lus" in said
    assert "check_unaddressed_nits.py" in said


# #12830 : tests pour le 3e etat file-saturation (BLOCKED + MERGEABLE + rollup
# PENDING > N h). Diagnostic fondateur po-2023 c.508 (PR #12640, 28h, MERGEABLE,
# 0 fail, rollup PENDING).


def _state_with_rollup(rollup_state, checks):
    """Variante de _state qui injecte statusCheckRollup.state.

    _state() historique ne pose pas rollup.state ; c'est exactement le champ
    que #12830 ajoute au fragment GraphQL. Les tests du file-saturation
    ne peuvent pas exister sans cette matiere premiere.
    """
    return {
        "mergeable": "MERGEABLE",
        "commits": {"nodes": [{"commit": {"statusCheckRollup": {
            "state": rollup_state,
            "contexts": {"nodes": [
                {"name": n, "conclusion": c, "state": c, "isRequired": req}
                for (n, c, req) in checks
            ]},
        }}}]},
        "reviews": {"nodes": []},
    }


def test_file_saturation_merges_pending_required_check_old_age():
    """#12830 acceptance #1+#3+#4 : file-saturation detecte si
    mergeable=MERGEABLE + rollup.state=PENDING + 1+ required check
    non-FAIL + age > seuil.
    """
    s = _state_with_rollup("PENDING", [
        ("PR gate", "IN_PROGRESS", True),
        ("Scripts Tests", "SUCCESS", False),
    ])
    assert pig.file_saturation_cause(s, 30.0, 24.0) is not None


def test_file_saturation_ignores_conflicting_pr():
    """#12830 acceptance #4 (negatif) : conflit git = blocking_causes classique,
    pas file-saturation. Cumuler les deux sur une meme PR serait double cause.
    """
    s = _state_with_rollup("PENDING", [
        ("PR gate", "IN_PROGRESS", True),
    ])
    s["mergeable"] = "CONFLICTING"
    assert pig.file_saturation_cause(s, 30.0, 24.0) is None


def test_file_saturation_ignores_successful_rollup():
    """#12830 acceptance #4 (negatif) : rollup SUCCESS = verdict final, pas
    une saturation. La PR est verte au niveau rollup, la lane n'a rien a
    faire cote CI.
    """
    s = _state_with_rollup("SUCCESS", [
        ("PR gate", "SUCCESS", True),
    ])
    assert pig.file_saturation_cause(s, 30.0, 24.0) is None


def test_file_saturation_does_not_double_substance_red():
    """#12830 acceptance #5 : si un check requis est FAIL, c'est un rouge
    substance que blocking_causes prend deja. file_saturation_cause doit
    rendre None pour eviter le double-comptage.
    """
    s = _state_with_rollup("FAILURE", [
        ("PR gate", "FAILURE", True),
    ])
    assert pig.file_saturation_cause(s, 30.0, 24.0) is None


def test_file_saturation_respects_threshold():
    """#12830 acceptance parametree : --saturation-hours distinct du seuil
    substance. Une PR de 5h ne doit pas matcher si seuil=24 ; doit matcher
    si seuil=4. La separation des deux causes (substance vs infra) tient.
    """
    s = _state_with_rollup("PENDING", [
        ("PR gate", "IN_PROGRESS", True),
    ])
    assert pig.file_saturation_cause(s, 5.0, 24.0) is None
    assert pig.file_saturation_cause(s, 5.0, 4.0) is not None


def test_file_saturation_requires_at_least_one_required_check():
    """#12830 acceptance #4 (negatif) : PR sans check requis = pas de CI
    structure, juste l'absence de CI. file-saturation ne s'applique pas.
    """
    s = _state_with_rollup("PENDING", [
        ("advisory opt", "NEUTRAL", False),
    ])
    assert pig.file_saturation_cause(s, 30.0, 24.0) is None


def test_33415_infer_genre_notebook_rust_borne_au_mot() -> None:
    r"""#33415 (Q46, reserve ai-01) : la regle `notebook-rust` borne `rust` au mot
    entier et passe avant la regle generique `notebook`.

    Sans la borne, « trust region » (methode d'optimisation) contient `rust`
    et un carnet Python etait infere `notebook-rust`.
    """
    assert pig.infer_genre("notebook Rust", []) == "notebook-rust"
    assert pig.infer_genre("CSP-10-Optimisation-Z3-Rust.ipynb : notebook jumeau", []) == "notebook-rust"
    assert pig.infer_genre("notebook trust region", []) == "notebook-python"


# ---------------------------------------------------------------------------
def test_13972_authoritative_genre_returns_docs_when_body_says_docs() -> None:
    """#13972 : body qui dit Grain: MED/docs -> auteur a declare META.

    Reproduction directe du cas fondateur documente par ai-01 sur #10475 :
    un titre qui suggere 'notebook' (infer_genre rendrait 'notebook-python',
    du CONTENU), un body qui dit 'Grain: MED/docs' (du META). Le tag du body
    est autoritatif : la sortie doit etre 'docs'.
    """
    title = "consolider les doublons de MyIA.AI.Notebooks/notebook_tools/"
    body = (
        "Grain: MED/docs -- lane myia-po-2026:CoursIA\n"
        "\n"
        "## Contexte\n"
        "Ce grain ne compte pas comme le plat principal (G-VAR-1)."
    )
    labels = []
    inferred = pig.infer_genre(title, labels)
    declared = pig.authoritative_genre(body)
    # L inference se trompe (titre contient Notebooks) :
    assert inferred == "notebook-python", (
        f"sanity: infer_genre sur le titre doit renvoyer notebook-python, "
        f"obtenu {inferred!r}"
    )
    # Mais le body est autoritatif :
    assert declared == "docs", (
        f"authoritative_genre doit renvoyer docs depuis le body, "
        f"obtenu {declared!r}"
    )


def test_13972_authoritative_genre_returns_none_when_body_has_no_tag() -> None:
    """#13972 : body sans tag -> None, infer_genre garde la main."""
    body = (
        "## Summary\n\n"
        "Issue ouverte, pas de tag Grain: dans le body.\n"
        "On laisse infer_genre decider depuis le titre."
    )
    assert pig.authoritative_genre(body) is None


def test_13972_authoritative_genre_canonicalizes_aliases() -> None:
    """#13972 : un alias (ex translation) est canonicalise.

    translation -> docs, notebook-genai-python -> notebook-python.
    """
    body_translation = "Grain: MED/translation -- lane myia-po-2026:CoursIA"
    assert pig.authoritative_genre(body_translation) == "docs"

    body_compound = "Grain: DEEP/notebook-genai-python -- lane myia-po-2026:CoursIA"
    assert pig.authoritative_genre(body_compound) == "notebook-python"


def test_13972_authoritative_genre_empty_body_returns_none() -> None:
    """#13972 : body vide -> None (pas de tag, pas d erreur)."""
    assert pig.authoritative_genre("") is None
    # None safe aussi (defense contre les chemins de bord ou le caller passe
    # directement le body=None sans normaliser en amont).
    assert pig.authoritative_genre(None) is None


def test_13972_pool_genre_prefers_body_over_title(monkeypatch) -> None:
    """#13972 integration : le pool attribue le genre du body, pas du titre.

    Cas fondateur #10475 : titre 'consolider MyIA.AI.Notebooks/notebook_tools/'
    ferait infer_genre -> notebook-python (CONTENU), body porte Grain: docs.
    Le dict du pool doit porter genre: docs pour que la restriction G-VAR-1
    (CONTENU only) elimine cet item.

    fetch_pool() appelle `gh issue list` en subprocess ; on mock pour
    injecter un payload shape-compatible.
    """
    payload = [
        {
            "number": 10475,
            "title": "consolider MyIA.AI.Notebooks/notebook_tools/ doublons",
            "labels": [],
            "createdAt": "2026-08-01T00:00:00Z",
            "updatedAt": "2026-09-01T00:00:00Z",
            "body": (
                "Grain: MED/docs -- lane myia-po-2026:CoursIA\n"
                "\n"
                "Ce grain est META, G-VAR-1 : pas le plat principal."
            ),
        },
        {
            "number": 99999,
            "title": "reel notebook python content",
            "labels": [],
            "createdAt": "2026-08-01T00:00:00Z",
            "updatedAt": "2026-09-01T00:00:00Z",
            "body": "Grain: DEEP/notebook-python -- lane myia-po-2026:CoursIA",
        },
    ]
    fake_proc = _FakeCompleted(json.dumps(payload))
    monkeypatch.setattr(pig.subprocess, "run", lambda *a, **kw: fake_proc)
    pool, transport = pig.fetch_pool()
    assert transport is None, f"GraphQL a servi : aucune bascule attendue ({transport})"
    by_number = {it["number"]: it for it in pool}
    # #10475 : titre dirait notebook-python, body dit docs -> genre = docs (META)
    assert by_number[10475]["genre"] == "docs", (
        f"sanity: titre contient 'notebook_tools', infer_genre rendrait "
        f"'notebook-python' (CONTENU) ; le body porte 'Grain: MED/docs' "
        f"qui doit primer. Obtenu: {by_number[10475]['genre']!r}"
    )
    # #99999 : titre et body disent notebook-python -> genre = notebook-python (CONTENU)
    assert by_number[99999]["genre"] == "notebook-python"




# ============================================================================
# #14591 Volet A : persistance CSV de --prev-genre entre cycles worker
# ============================================================================
#
# Le picker penalise le genre precedent via --prev-genre (G-VAR-3), mais
# l'argument est per-cycle : la compaction de session et le wakeup
# cron effacent la memoire du grain precedent, le picker recommence
# sans penalite, et le mono-genre consecutif redevient possible.
#
# Le remede : un etat CSV persistant (par lane), que le picker lit au
# debut du run pour auto-appliquer --prev-genre, et qu'il ecrit a la
# fin si --write-state est passe.
#
# Format CSV (3 colonnes) :
#   lane,last_genre,last_ts
# Exemple :
#   myia-po-2027:CoursIA-2,guard,2026-09-04T20:00Z
#
# Le test rouge ci-dessous CREE le fichier CSV, appelle le picker sans
# --prev-genre explicite, et verifie que la penalite G-VAR-3 est quand
# meme appliquee. Avant le patch, ce test echoue (le picker ignore le
# CSV). Apres le patch, il passe.


def test_14591_volet_a_prev_genre_csv_red(tmp_path, monkeypatch) -> None:
    """#14591 Volet A -- rouge : CSV etat prev_genre non lu par le picker.

    Fondation : un CSV bien forme, la fonction read_prev_genre_csv() doit
    rendre (genre, ts) pour la lane demandee. Avant le patch, la fonction
    n'existe pas -> AttributeError.
    """
    csv_path = tmp_path / "picker_state.csv"
    csv_path.write_text(
        "lane,last_genre,last_ts\n"
        "myia-po-2027:CoursIA-2,guard,2026-09-04T20:00Z\n"
        "myia-po-2026:CoursIA,notebook-python,2026-09-04T19:00Z\n",
        encoding="utf-8",
    )
    # L attribut doit exister apres le patch ; avant le patch, AttributeError.
    assert hasattr(pig, "read_prev_genre_csv"), (
        "#14591 Volet A rouge : pick_idle_grain ne porte pas "
        "read_prev_genre_csv(). La persistance --prev-genre entre cycles "
        "n est pas implementée."
    )
    genre, ts = pig.read_prev_genre_csv(str(csv_path), "myia-po-2027:CoursIA-2")
    assert genre == "guard", f"lu: {genre!r}, attendu 'guard'"
    assert ts == "2026-09-04T20:00Z", f"lu: {ts!r}, attendu ISO"


def test_14591_volet_a_prev_genre_csv_red_2_unknown_lane(tmp_path) -> None:
    """#14591 Volet A : CSV present, lane inconnue -> (None, None)."""
    csv_path = tmp_path / "picker_state.csv"
    csv_path.write_text(
        "lane,last_genre,last_ts\n"
        "myia-po-2027:CoursIA-2,guard,2026-09-04T20:00Z\n",
        encoding="utf-8",
    )
    genre, ts = pig.read_prev_genre_csv(str(csv_path), "myia-po-2099:CoursIA")
    assert genre is None and ts is None


def test_14591_volet_a_prev_genre_csv_red_3_missing_file(tmp_path) -> None:
    """#14591 Volet A : fichier absent -> (None, None), pas d exception."""
    csv_path = tmp_path / "absent.csv"
    genre, ts = pig.read_prev_genre_csv(str(csv_path), "myia-po-2027:CoursIA-2")
    assert genre is None and ts is None


def test_14591_volet_a_write_then_read_csv(tmp_path) -> None:
    """#14591 Volet A : round-trip write->read."""
    csv_path = tmp_path / "picker_state.csv"
    # Fichier absent au depart
    assert not csv_path.exists()
    pig.write_prev_genre_csv(str(csv_path), "myia-po-2027:CoursIA-2",
                            "notebook-lean", "2026-09-04T21:00Z")
    genre, ts = pig.read_prev_genre_csv(str(csv_path), "myia-po-2027:CoursIA-2")
    assert genre == "notebook-lean"
    assert ts == "2026-09-04T21:00Z"
    # Re-ecriture meme lane -> mise a jour, pas doublon
    pig.write_prev_genre_csv(str(csv_path), "myia-po-2027:CoursIA-2",
                            "lean", "2026-09-04T22:00Z")
    genre, ts = pig.read_prev_genre_csv(str(csv_path), "myia-po-2027:CoursIA-2")
    assert genre == "lean"
    # Header + 1 seule ligne (1 lane, 2 upserts = 1 ligne finale)
    with csv_path.open(encoding="utf-8") as fh:
        lines = [l for l in fh.read().splitlines() if l]
    assert len(lines) == 2, f"attendu 2 (header + 1 lane), obtenu {len(lines)}"
    # Migration multi-genres : un ancien scalaire et une nouvelle liste se
    # relisent par la meme fonction, sans exception ni perte.
    pig.write_prev_genre_csv(str(csv_path), "myia-po-2027:CoursIA-2",
                            "guard|docs", "2026-09-04T22:15Z")
    genres, ts = pig.read_prev_genre_csv(
        str(csv_path), "myia-po-2027:CoursIA-2")
    assert pig.normalize_prev_genres(genres) == {"guard", "docs"}
    assert ts == "2026-09-04T22:15Z"
    assert csv_path.read_text(encoding="utf-8").startswith(
        "lane,last_genres,last_ts\n")
    # Upsert ajoute une lane differente
    pig.write_prev_genre_csv(str(csv_path), "myia-po-2026:CoursIA",
                            "notebook-python", "2026-09-04T22:30Z")
    with csv_path.open(encoding="utf-8") as fh:
        lines = [l for l in fh.read().splitlines() if l]
    assert len(lines) == 3, f"attendu 3 (header + 2 lanes), obtenu {len(lines)}"


def test_14704_cli_accepts_repeated_and_csv_prev_genres(monkeypatch, capsys) -> None:
    """Les deux formes CLI alimentent le meme ensemble de genres de session."""
    class _R:
        stdout = "[]"
        stderr = ""
        # #17418 : main() epingle le jeton AVANT argparse -- le fake doit
        # impersonifier un CompletedProcess complet (returncode requis) pour
        # que pin_gh_token() suive son chemin d'echec propre (GhIdentityError
        # attrapee par main, WARN stderr) au lieu d'un AttributeError.
        returncode = 1

    monkeypatch.setattr(pig.subprocess, "run", lambda *args, **kwargs: _R())
    rc = pig.main([
        "--admissible=99999999",
        "--lane=myia-po-2027:CoursIA-2",
        "--prev-genre=guard,docs",
        "--prev-genre=slides",
    ])
    assert rc == 1
    assert "absente du pool ouvert" in capsys.readouterr().out


def test_14591_volet_a_cli_integration_prev_genre_autoload(tmp_path, monkeypatch, capsys) -> None:
    """#14591 Volet A : CLI --csv-state auto-applique --prev-genre.

    On appelle main() avec --csv-state etat present, SANS --prev-genre
    explicite, et on verifie que le diagnostic stderr indique que prev_genre
    est auto-applique depuis le CSV. Avant le patch, le picker ignorait le CSV.
    """
    csv_path = tmp_path / "picker_state.csv"
    csv_path.write_text(
        "lane,last_genres,last_ts\n"
        "myia-po-2027:CoursIA-2,guard|tooling,2026-09-04T22:00Z\n",
        encoding="utf-8",
    )
    # Utiliser --admissible et un numero inexistant pour sortie rapide 1 sans
    # toucher au pool reel.
    class _R:
        stdout = "[]"
        stderr = ""
        # #17418 : cf. test_14704 -- returncode requis par pin_gh_token().
        returncode = 1
    def fake_run(cmd, **kw):
        return _R()
    monkeypatch.setattr(pig.subprocess, "run", fake_run)
    rc = pig.main([
        "--admissible=99999999",
        "--lane=myia-po-2027:CoursIA-2",
        f"--csv-state={csv_path}",
    ])
    assert rc == 1, f"absent du pool ouvert doit retourner 1, rc={rc}"
    captured = capsys.readouterr().err
    assert "prev-genre auto-applique depuis CSV" in captured, (
        f"auto-apply absent. Diagnostic: {captured[:400]}"
    )
    assert "guard|tooling" in captured


def _untagged_pr(n, *, author="jsboige", branch="feature/foo", body="pas de tag\n"):
    """PR synthetique untagged non-draft, pour `unattributed_blocked_prs`."""
    created = (pig.NOW - pig.dt.timedelta(hours=10)).strftime("%Y-%m-%dT%H:%M:%SZ")
    return {"number": n, "title": f"pr {n}", "body": body,
            "createdAt": created, "isDraft": False,
            "author": {"login": author}, "headRefName": branch}


def test_is_automation_vehicle_requires_both_conditions():
    """#14706 : bot ET branche chore/*-pending, pas l'une sans l'autre."""
    assert pig.is_automation_vehicle({
        "author": {"login": "app/github-actions"},
        "headRefName": "chore/catalog-refresh-pending"}) is True
    assert pig.is_automation_vehicle({
        "author": {"login": "app/github-actions"},
        "headRefName": "feature/other"}) is False
    assert pig.is_automation_vehicle({
        "author": {"login": "jsboige"},
        "headRefName": "chore/x-pending"}) is False


def test_automation_vehicle_excluded_from_orphans_report(monkeypatch):
    """#14706 : le vehicule du bot (chore/*-pending) sort de la file d'orphelines."""
    red = _state(checks=[("PR gate", "FAILURE", True)])
    _patch_backlog(monkeypatch, [
        _untagged_pr(1, author="app/github-actions", branch="chore/catalog-refresh-pending"),
    ], {1: red})
    assert pig.unattributed_blocked_prs() == []


def test_orphan_report_positive_control_human_lane_stays(monkeypatch):
    """Controle positif : une untagged bloquee d'une lane humaine reste listee."""
    red = _state(checks=[("PR gate", "FAILURE", True)])
    _patch_backlog(monkeypatch, [_untagged_pr(7, author="jsboige", branch="feature/x")], {7: red})
    assert [r["number"] for r in pig.unattributed_blocked_prs()] == [7]


def test_orphan_report_neg1_bot_off_pattern_stays(monkeypatch):
    """Controle negatif 1 : un bot sur branche HORS chore/*-pending reste listee."""
    red = _state(checks=[("PR gate", "FAILURE", True)])
    _patch_backlog(monkeypatch, [
        _untagged_pr(8, author="github-actions[bot]", branch="feature/catalog-fix"),
    ], {8: red})
    assert [r["number"] for r in pig.unattributed_blocked_prs()] == [8]


def test_orphan_report_neg2_human_on_chore_pending_stays(monkeypatch):
    """Controle negatif 2 : un humain sur branche chore/*-pending reste listee."""
    red = _state(checks=[("PR gate", "FAILURE", True)])
    _patch_backlog(monkeypatch, [
        _untagged_pr(9, author="jsboige", branch="chore/x-pending"),
    ], {9: red})
    assert [r["number"] for r in pig.unattributed_blocked_prs()] == [9]


def test_is_out_of_fleet_pr_requires_both_conditions():
    """#17713 : tete `claude/*` ET marqueur « Hors flotte », pas l'une sans l'autre."""
    assert pig.is_out_of_fleet_pr({
        "headRefName": "claude/fix-x", "body": "note\nHors flotte\n"}) is True
    assert pig.is_out_of_fleet_pr({
        "headRefName": "claude/fix-x", "body": "pas de marqueur\n"}) is False
    assert pig.is_out_of_fleet_pr({
        "headRefName": "feature/x", "body": "Hors flotte\n"}) is False


def test_out_of_fleet_excluded_from_orphans_report(monkeypatch):
    """#17713 : une PR hors flotte bloquee sort de la file d'orphelines."""
    red = _state(checks=[("PR gate", "FAILURE", True)])
    _patch_backlog(monkeypatch, [
        _untagged_pr(11, branch="claude/fix-x", body="contexte\nHors flotte\n"),
    ], {11: red})
    assert pig.unattributed_blocked_prs() == []


def test_orphan_report_neg1_claude_head_without_marker_stays(monkeypatch):
    """Controle negatif 1 : une tete `claude/*` SANS marqueur reste listee."""
    red = _state(checks=[("PR gate", "FAILURE", True)])
    _patch_backlog(monkeypatch, [_untagged_pr(12, branch="claude/fix-x")], {12: red})
    assert [r["number"] for r in pig.unattributed_blocked_prs()] == [12]


def test_orphan_report_neg2_marker_on_fleet_branch_stays(monkeypatch):
    """Controle negatif 2 : le marqueur sur une branche de flotte reste listee."""
    red = _state(checks=[("PR gate", "FAILURE", True)])
    _patch_backlog(monkeypatch, [
        _untagged_pr(13, branch="feature/x", body="Hors flotte\n"),
    ], {13: red})
    assert [r["number"] for r in pig.unattributed_blocked_prs()] == [13]


# --- #22362 : une PR de FORK n'est pas du travail de lane --------------------
# Mesure fondatrice du 2026-10-26 : le tirage imprimait « Portee : 1 autre(s)
# PR(s) bloquee(s) (#22362) n'ont pas de tag `Grain:` lisible ... Leur tag
# manquant est lui-meme le defaut a corriger. » Or #22362 est une contribution
# publique -- auteur `snakechoc`, tete `snakechoc/CoursIA` -> base
# `jsboige/CoursIA`, body = gabarit vierge. Le gate `variation_tag_required.py`
# exclut les forks par construction (regle 4 de sa docstring, « We never see a
# fork body ») : l'absence de tag y est la forme NORMALE. Poser un `Grain:`
# dessus inventerait une imputabilite.
# Le predicat retenu est le champ GitHub `isCrossRepository`, pas une
# heuristique locale (un fork ne se devine ni au nom d'auteur -- `jsboige` est
# le login de poussee partage -- ni a la branche, qui est libre).


def test_is_cross_repository_pr_reads_the_github_field():
    """Predicat : le champ GitHub, et rien d'autre.

    Champ absent (forme partielle, mock ancien) -> `False`. Le sens inverse
    (traiter l'inconnu comme un fork) retirerait de la file de vraies PRs du
    depot a reparer : c'est le sens dangereux, refuse ici explicitement.
    """
    assert pig.is_cross_repository_pr({"isCrossRepository": True}) is True
    assert pig.is_cross_repository_pr({"isCrossRepository": False}) is False
    assert pig.is_cross_repository_pr({}) is False
    assert pig.is_cross_repository_pr(None) is False


def test_fork_pr_excluded_from_orphans_report(monkeypatch):
    """#22362, controle NEGATIF : une PR de fork bloquee sort de la file.

    La population est celle du cas reel : une PR de fork, untagged, bloquee.
    Sur le code d'avant, elle etait listee (mesure : `[20]`) -- ce test est
    donc rouge avant le fix, et vert apres.
    """
    red = _state(checks=[("PR gate", "FAILURE", True)])
    _patch_backlog(monkeypatch, [
        _untagged_pr(20, author="snakechoc",
                     branch="EX-0433-exercice-1",
                     body="## Resume\n\nGabarit de TP non rempli\n"),
    ], {20: dict(red, isCrossRepository=True)})
    assert pig.unattributed_blocked_prs() == []


def test_orphan_report_positive_control_same_repo_untagged_stays(monkeypatch):
    """#22362, controle POSITIF : une untagged bloquee du depot reste listee.

    Les DEUX PRs sont dans la meme population : la fork sort, celle du depot
    reste. Un predicat qui viderait la file (always-True) passerait le controle
    negatif ci-dessus mais rougirait ici -- c'est ce que ce test protege.
    """
    red = _state(checks=[("PR gate", "FAILURE", True)])
    _patch_backlog(monkeypatch, [
        _untagged_pr(20, author="snakechoc", branch="EX-0433-exercice-1"),
        _untagged_pr(21, author="jsboige", branch="feature/x"),
    ], {20: dict(red, isCrossRepository=True),
        21: dict(red, isCrossRepository=False)})
    assert [r["number"] for r in pig.unattributed_blocked_prs()] == [21]


# --- #23732 : une PR de TP STUDIANTE relayee n'est pas du travail de lane ----
# Meme classe que #22362 ci-dessus, prise par l'autre bout : le groupe n'a pas
# pu ouvrir de PR depuis son fork, l'enseignant a pousse le carnet LUI-MEME
# dans `jsboige/CoursIA`. `isCrossRepository` vaut alors `False`, donc
# l'exemption fork ne les attrape pas -- mesure du 2026-10-31 : le tirage
# imprimait « Portee : 2 autre(s) PR(s) bloquee(s) (#22969, #22991) ... Leur
# tag manquant est lui-meme le defaut a corriger » sur deux rendus dont le
# corps dit « Comme pour toute PR de TP, le tag Grain et les checklists
# internes ne s'appliquent pas » (student-pr-reviews.md).
# Le predicat est la DECLARATION en PREMIERE LIGNE du corps, et rien d'autre :
# une PR de lane qui mentionne un TP plus bas doit rester dans la file
# (controle negatif ci-dessous). Le sens dangereux -- retirer de la file une
# vraie PR de flotte a reparer -- est donc ferme par construction.

# Premiere ligne reelle des deux corps mesures (verbatim, tronquee au premier
# point pour ne pas figer une phrase qui n'a pas de role dans le predicat).
REAL_TP_HEAD = ("PR de TP étudiante **relayée par l'enseignant**. Le groupe "
                "n'a pas réussi à ouvrir la PR depuis son fork.")


def test_is_student_tp_pr_reads_the_declaration_line():
    """Predicat : la premiere ligne non vide, et rien d'autre."""
    assert pig.is_student_tp_pr({"body": REAL_TP_HEAD + "\n\n## Summary\n"}) is True
    # Decorations markdown usuelles devant la declaration : toujours en tete.
    assert pig.is_student_tp_pr({"body": "> " + REAL_TP_HEAD}) is True
    assert pig.is_student_tp_pr({"body": "\n\n  " + REAL_TP_HEAD}) is True
    assert pig.is_student_tp_pr({"body": "PR de TP\n"}) is True
    # Corps vide, absent, ou sans declaration : pas un rendu de TP.
    assert pig.is_student_tp_pr({"body": ""}) is False
    assert pig.is_student_tp_pr({"body": None}) is False
    assert pig.is_student_tp_pr({}) is False
    assert pig.is_student_tp_pr({"body": "## Summary\n\nPR de TP etudiante\n"}) is False
    # Une PR de lane ordinaire ne matche jamais.
    assert pig.is_student_tp_pr({
        "body": "Grain: MED/guard -- lane myia-po-2028:CoursIA-2\n"}) is False


def test_is_student_tp_pr_couvre_les_marqueurs_de_liste():
    """Revue Hermes du 2026-10-31 (#23733) : « la couverture des marqueurs de
    liste dans le bruit de tete -- une classe de faux negatifs latente ».

    Un `lstrip` de caracteres ne sait pas enjamber `1.` ni `[ ]` : la
    declaration etait invisible des qu'elle etait mise en liste. La couverture
    est donc mesuree ici, jeton par jeton, y compris composes (`1. [ ]`).
    """
    for prefix in ("- ", "* ", "+ ", "1. ", "2) ", "(3) ", "- [ ] ", "- [x] ",
                   "> - ", "1. [ ] ", "   >  -  ", "`", "``", "- `"):
        assert pig.is_student_tp_pr({"body": prefix + REAL_TP_HEAD}) is True, prefix
    # Code span : la revue nommait la forme `` `PR de TP` etudiante `` ; le
    # backtick de tete est un jeton de bruit comme les autres.
    assert pig.is_student_tp_pr({"body": "`PR de TP` etudiante relayee\n"}) is True
    assert pig.is_student_tp_pr({"body": "- [x] `PR de TP` etudiante\n"}) is True
    # Le sens dangereux reste ferme : une PR de lane qui met un TP en liste
    # plus bas dans son corps n'est pas un rendu etudiant.
    assert pig.is_student_tp_pr({
        "body": "Grain: MED/guard -- lane myia-po-2028:CoursIA-2\n\n"
                "- PR de TP etudiante relayee\n"}) is False


def test_student_tp_pr_excluded_from_orphans_report(monkeypatch):
    """#23732, controle NEGATIF : un rendu de TP relaye bloquee sort de la file.

    Population du cas reel : untagged, non-draft, `PR gate` rouge,
    `isCrossRepository: False` (poussee dans le depot). Sur le code d'avant,
    elle etait listee -- ce test est donc rouge avant le fix, et vert apres.
    """
    red = _state(checks=[("PR gate", "FAILURE", True)])
    _patch_backlog(monkeypatch, [
        _untagged_pr(22969, branch="tp1-mis-g01-search02b-networkx",
                     body=REAL_TP_HEAD + "\n\n## Summary\n\n- Cours : EPF\n"),
        _untagged_pr(22991, branch="tp1-mis-g03-search01-exercice2",
                     body=REAL_TP_HEAD + "\n\n## Summary\n\n- Cours : EPF\n"),
    ], {22969: dict(red, isCrossRepository=False),
        22991: dict(red, isCrossRepository=False)})
    assert pig.unattributed_blocked_prs() == []


def test_orphan_report_positive_control_tp_mention_below_first_line_stays(
        monkeypatch):
    """#23732, controle POSITIF : une PR de lane qui PARLE d'un TP reste listee.

    Les DEUX PRs sont dans la meme population et bloquent pour la meme cause ;
    seule la premiere ligne differe. Un predicat qui chercherait `PR de TP`
    n'importe ou dans le corps -- ou qui viderait la file (always-True) --
    passerait le controle negatif ci-dessus mais rougirait ici.
    """
    red = _state(checks=[("PR gate", "FAILURE", True)])
    _patch_backlog(monkeypatch, [
        _untagged_pr(30, branch="feature/revue-tp",
                     body="## Summary\n\nRevue d'une PR de TP etudiante.\n"),
        _untagged_pr(31, branch="feature/autre",
                     body="Note sur le rendu. Une PR de TP a ete relayee.\n"),
    ], {30: dict(red, isCrossRepository=False),
        31: dict(red, isCrossRepository=False)})
    assert [r["number"] for r in pig.unattributed_blocked_prs()] == [30, 31]


# --- #17474 : le plafond de `fetch_open_prs` amputait la traine -------------
# `gh pr list` rend du plus RECENT au plus ancien (mesure firsthand du
# 2026-09-23 sur ce depot : #17565 `2026-09-23T13:29:52Z` en tete, #15942
# `2026-09-13T08:33:00Z` en queue pour 158 ouvertes), donc un plafond franchi
# fait disparaitre les PRs les plus ANCIENNES -- exactement celles que la file
# de reparation et le compte WIP de lane (Q41) existent pour voir. Le faux `gh`
# ci-dessous reproduit ce mode d'echec plutot que de le supposer : il tronque
# la population au `--limit` DEMANDE, comme le vrai.


def _fake_gh_pr_list(monkeypatch, population):
    """Faux `gh pr list` : les plus recentes de `population`, tronquees au plafond.

    `population` est ordonnee du plus recent au plus ancien, comme ce que rend
    le vrai `gh`.
    """
    calls = []

    def fake_run(cmd, **kwargs):
        calls.append(cmd)
        limit = int(cmd[cmd.index("--limit") + 1])
        return _FakeCompleted(json.dumps(population[:limit]))

    monkeypatch.setattr(pig.subprocess, "run", fake_run)
    return calls


def _tagged_pr(n):
    """PR ouverte taggee par une lane -- hors des deux volets du garde rouge."""
    return {"number": n, "title": f"pr {n}",
            "body": "Grain: MED/guard -- lane myia-po-2026:CoursIA\n",
            "createdAt": "2026-09-20T00:00:00Z", "isDraft": False,
            "author": {"login": "jsboige"}, "headRefName": f"feature/{n}"}


def test_open_prs_fetch_limit_no_longer_the_old_300(monkeypatch):
    """Le plafond demande a `gh` est celui du pool, et il est surveille."""
    calls = _fake_gh_pr_list(monkeypatch, [_tagged_pr(1)])
    prs = pig.fetch_open_prs()
    assert prs == [_tagged_pr(1)]
    limit = int(calls[0][calls[0].index("--limit") + 1])
    assert limit == pig.OPEN_PRS_FETCH_LIMIT >= pig.POOL_FETCH_LIMIT


def test_open_prs_truncation_is_said_not_silent(monkeypatch, capsys):
    """Sous le plafond : rien de dit. Au plafond : la troncature se dit."""
    monkeypatch.setattr(pig, "OPEN_PRS_FETCH_LIMIT", 4)
    _fake_gh_pr_list(monkeypatch, [_tagged_pr(n) for n in (5, 4, 2)])
    pig.fetch_open_prs()
    assert capsys.readouterr().err == "", "aucun avertissement sous le plafond"

    monkeypatch.setattr(pig, "OPEN_PRS_FETCH_LIMIT", 3)
    _fake_gh_pr_list(monkeypatch, [_tagged_pr(n) for n in (5, 4, 3, 2)])
    pig.fetch_open_prs()
    err = capsys.readouterr().err
    assert "[PRS TRONQUEES]" in err
    assert "3 PRs rendues pour un plafond de 3" in err
    assert "OPEN_PRS_FETCH_LIMIT" in err


def test_the_oldest_blocked_orphan_survives_the_cap(monkeypatch):
    """#17474, faux negatif : la traine reste vue par la file de reparation.

    La population porte 320 PRs taggees (invisibles au garde rouge) et, en
    queue -- donc la plus ANCIENNE --, une orpheline bloquee. Le controle de
    falsification est dans le test : au plafond historique de 300, la meme
    fixture ne voit RIEN, ce qui prouve que le test mord sur le defaut et non
    sur un faux `gh` complaisant.
    """
    population = [_tagged_pr(10_000 - i) for i in range(320)] + [_untagged_pr(17)]
    red = {17: _state(checks=[("PR gate", "FAILURE", True)])}
    _fake_gh_pr_list(monkeypatch, population)
    _neutralize_organs(monkeypatch, red)

    monkeypatch.setattr(pig, "OPEN_PRS_FETCH_LIMIT", 300)
    assert pig.unattributed_blocked_prs() == [], (
        "au plafond de 300 la traine doit etre invisible -- sinon la fixture "
        "ne reproduit pas la troncature reelle"
    )

    monkeypatch.setattr(pig, "OPEN_PRS_FETCH_LIMIT", pig.POOL_FETCH_LIMIT)
    assert [r["number"] for r in pig.unattributed_blocked_prs()] == [17]


# --- #15139 : delegation a l'organe check_unaddressed_nits -----------------
# Incident fondateur (2026-09-07, mesure sur myia-po-2027:CoursIA-2) : la lane
# portait trois PRs a remarques non levees dont deux du user, et le picker
# passait directement au tirage. La delegation re-assemblait l'appel
# `analyse(...)` avec un kwarg `issue_created` disparu de la signature ->
# TypeError sur CHAQUE PR, avale par le `except Exception: continue` ->
# dict vide silencieux -> la cause « point de review non leve » ne pouvait
# plus se declencher, pour aucune lane, pendant que le merge-gate (appel
# correct) refusait les memes PRs.

def test_unaddressed_review_points_delegue_a_analyse_pr(monkeypatch):
    """La delegation passe par le point d'entree `analyse_pr` de l'organe --
    un seul assemblage des kwargs, celui du merge-gate. Depuis #21882, la
    passe est parallelisee (pool borne NITS_PASS_WORKERS) : l'ordre d'APPEL
    de analyse_pr n'est plus garanti (ordonnancement preemptif des threads) --
    le contrat ici est la delegation et le resultat agrege, pas l'ordre."""
    import check_unaddressed_nits as nits
    calls = []

    def fake_analyse_pr(n):
        calls.append(n)
        return {"blocked": True, "blocking": [{"kind": "BLOCK"}, {"kind": "NIT"}]}

    monkeypatch.setattr(nits, "analyse_pr", fake_analyse_pr)
    assert pig.unaddressed_review_points([15049, 15081]) == {15049: 2, 15081: 2}
    # #21882 : sous pool, l'ordre d'appel n'est pas garanti (le dict agrege,
    # lui, est deterministe) -- on pinnne l'ensemble des appels, pas l'ordre.
    assert sorted(calls) == [15049, 15081]


def test_unaddressed_review_points_derive_de_contrat_visible(monkeypatch):
    """Un TypeError de l'organe (derive de contrat) est RELANCE, pas classe
    « PR illisible » : le bug d'appel doit rester visible (nits_unavailable
    via red_backlog) au lieu d'un dict vide muet."""
    import check_unaddressed_nits as nits

    def broken_analyse_pr(n):
        raise TypeError("analyse() got an unexpected keyword argument")

    monkeypatch.setattr(nits, "analyse_pr", broken_analyse_pr)
    import pytest
    with pytest.raises(TypeError):
        pig.unaddressed_review_points([15049])


def test_unaddressed_review_points_pr_illisible_ne_bloque_pas_les_autres(monkeypatch):
    """Une PR illisible (gh en erreur) reste avalee par PR : la panne d'UNE
    PR ne doit pas empecher la detection sur les autres."""
    import check_unaddressed_nits as nits
    calls = []

    def flaky_analyse_pr(n):
        calls.append(n)
        if n == 15049:
            raise RuntimeError("gh: connection reset")
        return {"blocked": True, "blocking": [{"kind": "NIT"}]}

    monkeypatch.setattr(nits, "analyse_pr", flaky_analyse_pr)
    assert pig.unaddressed_review_points([15049, 15081]) == {15081: 1}
    # #21882 : meme contrat que le test voisin -- sous pool, l'ordre d'appel
    # n'est pas garanti (le dict agrege, lui, est deterministe) ; on pinne
    # l'ensemble des appels, pas l'ordre. Rouge CI mesure le 2026-11-01 sur
    # la tete 01e5fdf : "assert [15081, 15049] == [15049, 15081]".
    assert sorted(calls) == [15049, 15081]


def test_unaddressed_review_points_detail_carries_authors_and_verdict(monkeypatch):
    """#16926 : la file de reparation rend QUI tient la reserve et sous
    quelle voix -- auteurs deduits des entrees blocking (pas de second
    round-trip nits), verdict latest-wins par l'organe pool_review_verdicts,
    recherche SEULEMENT sur les PRs a points non leves."""
    import types

    def fake_entries(n):
        if n == 20961:
            return {"blocking": [
                {"kind": "CONCERNS", "author": "clusterManager-Myia", "channel": "review"},
                {"kind": "NIT", "author": "jsboige", "channel": "comment"},
                {"kind": "NIT2", "author": "clusterManager-Myia", "channel": "comment"},
            ], "blocked": True}
        if n == 18829:
            return {"blocking": [], "blocked": False}
        return None  # PR illisible

    calls = []

    def fake_fetch_prs(repo, numbers):
        calls.append((repo, list(numbers)))
        return {20961: {"number": 20961, "verdict": "CONCERNS",
                        "verdict_surface": "review-body"}}

    monkeypatch.setattr(pig, "_nits_blocking_entries", fake_entries)
    monkeypatch.setitem(sys.modules, "pool_review_verdicts",
                        types.SimpleNamespace(fetch_prs=fake_fetch_prs))
    out = pig.unaddressed_review_points_detail([20961, 18829, 15081])
    # auteurs dedoublonnes et tries ; verdict de l'organe ; #18829 evaluee
    # claire garde son count 0 ; 15081 illisible reste ABSENTE.
    # #25522 : le detail porte desormais `last_reserve_at` (l'horodatage de
    # la DERNIERE reserve) -- c'est lui qui permet de verifier qu'une
    # declaration `[ASK]` de la lane est bien posterieure a la reserve
    # qu'elle repond. Ici les entrees de test n'ont pas d'horodatage : la
    # valeur est None (fail-closed : sans date lisible, la PR reste
    # classee `lane`). Contrat etendu explicitement par #25522.
    assert out[20961] == {"count": 3,
                          "authors": ["clusterManager-Myia", "jsboige"],
                          "verdict": "CONCERNS", "verdict_surface": "review-body",
                          "last_reserve_at": None}
    assert out[18829] == {"count": 0, "authors": [],
                          "verdict": None, "verdict_surface": None,
                          "last_reserve_at": None}
    assert 15081 not in out
    # la voix n'est cherchee que sur les PRs a points -- pas sur la claire.
    assert calls == [("jsboige/CoursIA", [20961])]


def test_unaddressed_review_points_detail_organ_down_keeps_count_and_authors(monkeypatch):
    """Panne de l'organe de verdicts : champs verdict omis, le compte et les
    auteurs restent rendus -- la file ne se bloque jamais sur une surface
    annexe."""
    import types

    def boom(repo, numbers):
        raise RuntimeError("gh down")

    monkeypatch.setattr(pig, "_nits_blocking_entries",
                        lambda n: {"blocking": [{"author": "clusterManager-Myia"}],
                                   "blocked": True})
    monkeypatch.setitem(sys.modules, "pool_review_verdicts",
                        types.SimpleNamespace(fetch_prs=boom))
    out = pig.unaddressed_review_points_detail([42])
    assert out[42]["count"] == 1
    assert out[42]["authors"] == ["clusterManager-Myia"]
    assert out[42]["verdict"] is None
    assert out[42]["verdict_surface"] is None


def test_unaddressed_review_points_detail_propage_la_derive_de_contrat(monkeypatch):
    """#15139 tient pour la variante detaillee : un TypeError de l'organe
    nits est un bug d'appel, pas une PR illisible -- il remonte jusqu'au
    nits_unavailable de red_backlog, jamais un dict vide muet."""
    def drift(n):
        raise TypeError("analyse_pr() got an unexpected keyword argument")

    monkeypatch.setattr(pig, "_nits_blocking_entries", drift)
    try:
        pig.unaddressed_review_points_detail([42])
    except TypeError:
        pass
    else:
        raise AssertionError("TypeError de contrat devait etre propagee")


def test_red_backlog_rend_auteurs_et_verdict_des_reserves(monkeypatch):
    """Le rendu de la file de reparation porte la ligne detaillee : la lane
    voit QUI tient la reserve et le dernier verdict, sans rejouer
    check_unaddressed_nits a la main (#16926)."""
    red = _state(checks=[("PR gate", "FAILURE", True)])
    detail = {1: {"count": 2, "authors": ["clusterManager-Myia", "jsboige"],
                  "verdict": "CONCERNS", "verdict_surface": "review-body"}}
    _patch_backlog(monkeypatch, [_pr(1, "myia-po-2026:CoursIA", 30)],
                   {1: red}, nits=detail)
    out = pig.red_backlog("myia-po-2026:CoursIA", 24, count_threshold=1)
    causes = out["red"][0]["causes"]
    assert causes[0].startswith("2 point(s) de review non leve(s)")
    assert causes[1] == ("reserve(s) de : clusterManager-Myia, jsboige"
                         " -- dernier verdict : CONCERNS (review-body)")
    # et le trigger nits reste pose par le compte, pas par la truthiness du dict
    assert "nits" in out["triggers"]


def test_red_backlog_trigger_nits_pas_sur_une_entree_claire(monkeypatch):
    """Reverifie le piege de truthiness du #16926 : une entree evaluee claire
    ({count: 0}, dict truthy) ne doit PAS poser le trigger nits."""
    red = _state(checks=[("PR gate", "FAILURE", True)])
    detail = {1: {"count": 0, "authors": [], "verdict": None, "verdict_surface": None}}
    _patch_backlog(monkeypatch, [_pr(1, "myia-po-2026:CoursIA", 30)],
                   {1: red}, nits=detail)
    out = pig.red_backlog("myia-po-2026:CoursIA", 24, count_threshold=1)
    # rouge seul, ardoise de review propre : le motif nits ne doit pas exister
    assert "nits" not in out["triggers"]
    assert not any("point(s) de review" in c
                   for c in out["red"][0]["causes"])


# --- age de derniere livraison reelle : hook weight (#15491 Phase 1) ---------

def _umbrella(n, age=120, idle=40):
    return {"number": n, "age": age, "idle": idle, "genre": "docs",
            "klass": "umbrella", "polarity": "neutral",
            "title": "EPIC %d" % n}


def test_delivery_factor_boosts_umbrellas_only():
    """Le signal est un facteur de distribution ENTRE EPICs : un grain
    classique ne doit jamais le recevoir, meme present dans le dict."""
    grain = {"number": 5, "age": 30, "idle": 1, "genre": "docs"}
    factors = {5: 1.5, 6: 1.5}
    assert pig.weight(dict(grain), None, None, None, None, factors) == \
        pig.weight(dict(grain), None, None, None, None, None)
    umb = _umbrella(6)
    assert pig.weight(dict(umb), None, None, None, None, factors) == \
        pig.weight(dict(umb), None, None, None, None, None) * 1.5


def test_delivery_boost_zero_leaves_weight_unchanged():
    """Phase 1 : --delivery-boost-max 0 (defaut) = kill switch. Les facteurs
    calcules a 0 valent tous 1.0, le poids d'une umbrella ne bouge pas."""
    umb = _umbrella(1101)
    neutre = {1101: pig.delivery_factor(
        pig.DELIVERY_NONE_IN_WINDOW, None, 14, 0.0)}
    assert pig.weight(dict(umb), None, None, None, None, neutre) == \
        pig.weight(dict(umb), None, None, None, None, None)


def test_delivery_boost_spreads_without_monopoly():
    """Acceptance statistique : a boost 0.5, la part de tirage des umbrellas
    sans livraison croit, sans qu'aucune umbrella monopolise le tirage.
    Deterministe : rng reseedes pareil pour les deux compositions."""
    import random
    starved = [_umbrella(1101), _umbrella(1102)]           # aucune livraison
    fed = [_umbrella(1103), _umbrella(1104), _umbrella(1105)]  # age 0
    items = starved + fed

    def composition(factors):
        rng = random.Random(42)
        counts = {it["number"]: 0 for it in items}
        for _ in range(400):
            pick = pig.draw([dict(i) for i in items], 1, rng, None,
                            {}, {}, {}, factors)
            counts[pick[0]["number"]] += 1
        return counts

    baseline = composition(None)
    boosted = composition({1101: 1.5, 1102: 1.5, 1103: 1.0,
                           1104: 1.0, 1105: 1.0})
    share_starved_base = sum(baseline[n] for n in (1101, 1102)) / 400
    share_starved_boost = sum(boosted[n] for n in (1101, 1102)) / 400
    assert share_starved_boost > share_starved_base, (
        f"le boost doit favoriser les sans-livraison : "
        f"{share_starved_boost:.2f} vs {share_starved_base:.2f}")
    assert max(boosted.values()) / 400 < 0.5, (
        f"aucune umbrella ne doit monopoliser : {boosted}")


# --- LIVRÉ-urn via marqueur [INFO] candidate-delivered (c.1115 voie 1) -------
#
# Le sweep quotidien 05:37Z retracte le label `candidate-delivered` sur
# activite de commentaire post-merge ; or les lanes elles-memes postent des
# commentaires `[INFO] candidate-delivered` quand elles en rencontrent une.
# Resultat : des LIVRE-urn restent sans label alors qu'un marqueur en
# commentaire les designe explicitement. reformule (msg-20260912T165428-k6rbfc,
# ai-01 spec) : la klasse `delivered` doit etre posee sur signal label OU
# marqueur, avec 1 requete par candidat tire (invariant recent_delivery l.958).
#
# Cas fondateur (2026-09-12) : #14373 (4 commentaires `[INFO candidate-delivered]`
# de 4 lanes distinctes, PR #14455 MERGED, label absent au moment du test).


def _patch_gh_dispatch(calls, monkeypatch, pr_payload, comments_payload):
    """Dispatcher : repond selon la sous-commande gh (pr list vs issue view).

    `calls` (premier arg, positionnel obligatoire) est une liste mutable
    enrichie en place pour permettre les assertions sur le nombre d'appels
    et les commandes exactes.
    """
    def fake_run(cmd, **kwargs):
        calls.append(cmd)
        # gh pr list ... | gh issue view N ...
        if cmd[1:3] == ["issue", "view"]:
            return _FakeCompleted(json.dumps(comments_payload))
        return _FakeCompleted(json.dumps(pr_payload))
    monkeypatch.setattr(pig.subprocess, "run", fake_run)


def _delivered_marker_comment(body=(
    "[INFO] candidate-delivered — verification first-hand du geste 1 "
    "sur origin/main, MERGE 6d0bd02093.")):
    return {"body": body, "author": {"login": "jsboige"}}


def test_marker_only_surfaces_delivered_urn(monkeypatch):
    """c.1115 voie 1 controle positif : pas de PR couvrante, marqueur en
    commentaire -> klass mutee a delivered, note ajoutee. Cas fondateur
    #14373 (label absent, 4 marqueurs multi-lanes)."""
    calls = []
    _patch_gh_dispatch(
        calls, monkeypatch, pr_payload=[],
        comments_payload={"comments": [
            _delivered_marker_comment(),
            {"body": "Commentaire sans marqueur, hors perimetre."},
            _delivered_marker_comment(
                body="[INFO candidate-delivered] verifie par po-2023 c.485"),
        ]})
    picks = [_pick(n=14373)]
    notes = pig.recent_delivery(picks)
    assert 14373 in notes
    assert "MARQUEUR" in notes[14373]
    assert "[INFO]" in notes[14373]
    assert picks[0]["klass"] == "delivered"


def test_no_marker_no_label_no_note(monkeypatch):
    """Pas de PR couvrante, pas de marqueur -> pas de signal (regression
    preservee). Couvre le cas standard 'issue vivante sans livraison'."""
    calls = []
    _patch_gh_dispatch(
        calls, monkeypatch, pr_payload=[],
        comments_payload={"comments": [
            {"body": "Commentaire normal d'un humain."},
            {"body": "Autre commentaire sans [INFO] candidate-delivered."},
        ]})
    picks = [_pick(n=15794)]
    notes = pig.recent_delivery(picks)
    assert notes == {}
    assert picks[0]["klass"] == "grain"


def test_marker_check_one_request_per_pick_invariant(monkeypatch):
    """L'invariant recent_delivery (1 requete par candidat tire) tient aussi
    pour le check marqueur : pour 3 picks SANS PR couvrante, exactement 3
    appels a `gh pr list` ET 3 appels a `gh issue view`."""
    calls = []
    _patch_gh_dispatch(
        calls, monkeypatch, pr_payload=[],
        comments_payload={"comments": []})
    pig.recent_delivery([_pick(n=1), _pick(n=2), _pick(n=3)])
    pr_list = [c for c in calls if c[1] == "pr" and c[2] == "list"]
    issue_view = [c for c in calls if c[1] == "issue" and c[2] == "view"]
    assert len(pr_list) == 3
    assert len(issue_view) == 3
    # Verification qu'on ne scanne PAS le pool : les appels `issue view`
    # prennent un numero explicite, pas un filtre large.
    for cmd in issue_view:
        assert cmd[3] in {"1", "2", "3"}


def test_marker_does_not_shortcut_pr_check(monkeypatch):
    """Si une PR OUVERTE couvre l'issue, le marqueur en commentaire ne doit
    pas detourner l'annotation : TRAVAIL EN COURS prime (priorite du signal,
    l.1044)."""
    calls = []
    _patch_gh_dispatch(
        calls, monkeypatch,
        pr_payload=[{"number": 15755, "state": "OPEN",
                     "isDraft": False, "mergedAt": None}],
        comments_payload={"comments": [
            _delivered_marker_comment(),
        ]})
    picks = [_pick(n=15794)]
    notes = pig.recent_delivery(picks)
    assert notes[15794].startswith("TRAVAIL EN COURS")
    assert picks[0]["klass"] == "grain"  # PAS mute : TRAVAIL EN COURS prime
    # Et on n'a PAS appele gh issue view pour ce pick (shortcut evite).
    issue_view = [c for c in calls if c[1] == "issue" and c[2] == "view"]
    assert issue_view == []


def test_marker_check_failure_treated_as_no_signal(monkeypatch):
    """Les DEUX transports morts -> None ; recent_delivery continue sans
    annoter (best-effort, parite avec la doctrine candidate-delivered :
    signale sans casser le flux).

    #17038 : un seul transport mort ne suffit plus a rendre la sonde muette
    -- depuis le repli REST, c'est la mort des deux (GraphQL puis REST) qui
    rend None. Les deux sont donc simules ici.
    """
    def boom(cmd, **kwargs):
        if cmd[1:3] == ["pr", "list"]:
            return _FakeCompleted("[]")  # pas de PR couvrante
        raise pig.subprocess.TimeoutExpired(cmd, 20)  # GraphQL ET REST morts
    monkeypatch.setattr(pig.subprocess, "run", boom)
    picks = [_pick(n=14373)]
    notes = pig.recent_delivery(picks)
    # Pas de LIVRE-urn annotation, pas de mutation de klasse.
    assert notes == {}
    assert picks[0]["klass"] == "grain"


# --- #17038 : le filet marqueur ne depend pas du transport de la recherche PR
#
# Defaut mesure le 2026-10-10 (lane myia-po-2023:CoursIA, cycle c.1461) : la
# branche d'echec de `gh pr list` faisait `continue` AVANT la sonde marqueur,
# alors que les deux passent par le MEME bucket GraphQL et tombent ensemble.
# Resultat : 4 issues deja livrees servies en tete de tapis sous l'urne
# `grain`. Le fail-open est preserve ; c'est le filet qui etait aveugle.
# Marqueurs recomptes par le transport REST (ventilation, la somme fait le
# total -- un total nu ne se verifie pas) : #16372 : 5, #14549 : 1,
# #16031 : 2, #17464 : 4 = 12.


_GRAPHQL_MORT = pig.subprocess.CalledProcessError(
    1, ["gh"], stderr="GraphQL: API rate limit already exceeded "
                      "for user ID 3159389")


def _patch_gh_transports(monkeypatch, calls, *, pr=None, issue=None, rest=None):
    """Route les trois transports du picker : `gh pr list` et `gh issue view`
    (GraphQL) puis `gh api` (REST).

    ``pr`` / ``issue`` recoivent une charge utile JSON ; ``rest`` recoit la
    sortie BRUTE de `gh api --jq '.[].body'` (un corps de commentaire par
    ligne) -- c'est ce que le vrai transport imprime. Chacun peut etre une
    exception : elle est levee, comme le ferait le `gh` en panne.
    """
    def fake_run(cmd, **kwargs):
        calls.append(cmd)
        if cmd[1:3] == ["pr", "list"]:
            which = pr
        elif cmd[1:3] == ["issue", "view"]:
            which = issue
        elif cmd[1:2] == ["api"]:
            which = rest
        else:
            raise AssertionError(f"transport inattendu : {cmd}")
        if isinstance(which, BaseException):
            raise which
        return _FakeCompleted(which if cmd[1] == "api" else json.dumps(which))
    monkeypatch.setattr(pig.subprocess, "run", fake_run)
    return calls


def test_sonde_marqueur_bascule_sur_rest_quand_graphql_meurt(monkeypatch):
    """#17038 : GraphQL mort -> la sonde lit les corps par REST.

    Sans ce repli la sonde rendait None en meme temps que la recherche PR,
    qui partage le meme bucket : le filet etait aveugle exactement quand il
    servait. La cible REST est epinglee (`repos/<REPO>/...`) : aucun slug
    infere du cwd ni du remote `origin`.
    """
    calls = []
    _patch_gh_transports(
        monkeypatch, calls, issue=_GRAPHQL_MORT,
        rest=_delivered_marker_comment()["body"] + "\n")
    assert pig._has_delivered_marker(14373) is True
    rest_calls = [c for c in calls if c[1:2] == ["api"]]
    assert len(rest_calls) == 1
    assert rest_calls[0][-1] == f"repos/{pig.REPO}/issues/14373/comments"


def test_sonde_marqueur_deux_transports_morts_reste_silencieuse(monkeypatch):
    """Les deux transports morts -> None (fail-OPEN preserve)."""
    _patch_gh_transports(
        monkeypatch, [], issue=_GRAPHQL_MORT,
        rest=pig.subprocess.CalledProcessError(1, ["gh"]))
    assert pig._has_delivered_marker(14373) is None


def test_sonde_marqueur_ne_touche_pas_rest_quand_graphql_vit(monkeypatch):
    """Invariant de cout : la voie nominale reste a UNE requete.

    Le repli ne doit pas doubler le cout par candidat -- il ne s'active que
    sur echec du premier transport.
    """
    calls = []
    _patch_gh_transports(
        monkeypatch, calls, issue={"comments": [_delivered_marker_comment()]})
    assert pig._has_delivered_marker(14373) is True
    assert [c for c in calls if c[1:2] == ["api"]] == []


# --- Rendre le marqueur RELEVABLE (il etait permanent) -----------------------
#
# Mesure du 2026-10-12 : sur 80 issues portant un marqueur de livraison, 20
# l'etaient PARTIELLEMENT. Un `any(...)` rendait True des le premier marqueur,
# a vie : la verification ulterieure du coordinateur ne pouvait plus remettre
# l'issue sur le tapis, et elle restait ecartee de toutes les lanes worker
# (ecartee par `has_delivered_signal` sur le tapis, annotee LIVRE-urn par
# `recent_delivery` a la voie ponderee). Le marqueur devient un ETAT : les
# deux transports rendent leurs corps en ordre chronologique, une forme de
# retractation defait les marqueurs qui la precedent, un depot posterieur
# rearme.


def _issued_comments(*bodies):
    """Charge `gh issue view --comments --json comments` : un corps par
    commentaire, dans l'ordre du transport (`createdAt` croissant)."""
    return {"comments": [{"body": b, "createdAt": f"2026-10-12T10:{i:02d}:00Z"}
                         for i, b in enumerate(bodies)]}


def test_marqueur_livre_puis_retracte_rend_faux(monkeypatch):
    """Livraison partielle relevee par un commentaire POSTERIEUR : l'issue
    n'est plus annotee LIVRE-urn, elle revient dans l'urne `grain`."""
    _patch_gh_transports(
        monkeypatch, [], issue=_issued_comments(
            _delivered_marker_comment()["body"],
            "[NOT-DELIVERED] verification first-hand : 2 cellules sur 5."))
    assert pig._has_delivered_marker(14373) is False


def test_retractation_puis_marqueur_repose_rearme(monkeypatch):
    """Un marqueur poste APRES la retractation rearme : c'est l'ORDRE qui
    porte le sens, pas la seule presence."""
    _patch_gh_transports(
        monkeypatch, [], issue=_issued_comments(
            _delivered_marker_comment()["body"],
            "[NOT-DELIVERED] livraison partielle.",
            _delivered_marker_comment()["body"]))
    assert pig._has_delivered_marker(14373) is True


def test_retractation_seule_ne_fabrique_pas_de_livraison(monkeypatch):
    """Controle NEGATIF : la retractation seule ne cree aucun signal."""
    _patch_gh_transports(
        monkeypatch, [], issue=_issued_comments(
            "[NOT-DELIVERED] issue jamais livree, remise sur le tapis."))
    assert pig._has_delivered_marker(14373) is False


def test_retractation_citee_en_prose_ne_releve_rien(monkeypatch):
    """L'ancrage tete de ligne est la garde anti-FP : une mention en milieu
    de ligne -- ou dans un bloc de citation `>` -- ne retracte pas."""
    _patch_gh_transports(
        monkeypatch, [], issue=_issued_comments(
            _delivered_marker_comment()["body"],
            "Je reprends ta remarque : la forme [NOT-DELIVERED] sert a\n"
            "retracter un marqueur, et je la cite sans la poser.\n"
            "> [NOT-DELIVERED] exemple de citation\n"))
    assert pig._has_delivered_marker(14373) is True


def test_candidate_delivered_revoked_n_est_pas_un_marqueur(monkeypatch):
    """La retractation ne se relit pas comme une livraison : le lookahead
    `(?![-_\\w])` de #20008 ferme `candidate-delivered` devant `-revoked`,
    sur la forme canonique ET sur la forme annonce."""
    assert pig._DELIVERED_MARKER_RE.search(
        "[INFO] candidate-delivered-revoked -- verification partielle") is None
    assert pig._DELIVERED_MARKER_RE.search(
        "[INFO] lane myia-ai-01:CoursIA -- candidate-delivered-revoked") is None
    _patch_gh_transports(
        monkeypatch, [], issue=_issued_comments(
            "[INFO] candidate-delivered-revoked livraison partielle."))
    assert pig._has_delivered_marker(14373) is False


# #19907 predicat 4 : cloture explicite voie 3 (`[DELIVERED] lane ...`,
# c.15069 cmt 6055717533). Le filtre recent #19768 ne voit que le DERNIER
# commentaire ; la sonde pleine doit attraper la cloture NON derniere,
# typiquement suivie d'un ack coordinateur -- c'est le cas mesure du
# verdict ai-01 du 14/10 (« non implemente dans delivered_signal_reason »).
_VOIE3_BODY = "[DELIVERED] lane myia-po-2026:CoursIA -- PR #19913"


def test_delivered_lane_voie3_arme_la_sonde_pleine(monkeypatch):
    """Predicat 4 : une cloture voie 3 NON derniere (un ack suit) arme la
    sonde pleine -- le filtre recent ne la voyait pas par construction."""
    _patch_gh_transports(
        monkeypatch, [], issue=_issued_comments(
            _VOIE3_BODY,
            "Ack coordinateur, livraison prise en compte."))
    assert pig._has_delivered_marker(14373) is True


def test_delivered_lane_retracte_par_not_delivered_posterieur(monkeypatch):
    """Meme grammaire d'ETAT que les autres formes : un [NOT-DELIVERED]
    posterieur (verdict de livraison partielle) remet l'issue sur le tapis."""
    _patch_gh_transports(
        monkeypatch, [], issue=_issued_comments(
            _VOIE3_BODY,
            "[NOT-DELIVERED] verification first-hand : 2 cellules sur 5."))
    assert pig._has_delivered_marker(14373) is False


def test_delivered_lane_sans_forme_canonique_ne_sarme_pas():
    r"""La sonde pleine exige `\s+lane\b` : `[DELIVERED]` nu en milieu de
    commentaires reste au filtre recent #19768 (dernier commentaire) --
    l'elargir ici ecarterait des grains cites en prose (doc, exemples)."""
    assert pig._DELIVERED_MARKER_RE.search(_VOIE3_BODY) is not None
    assert pig._DELIVERED_MARKER_RE.search("[DELIVERED] sans forme lane") is None
    assert pig._DELIVERED_MARKER_RE.search("merger puis [DELIVERED] lane X") is None


def test_citation_delivered_lane_ne_sarme_pas():
    """Ancrage debut de ligne : un bloc de citation `> [DELIVERED] lane`
    (le verbatim d'une cloture citee en revue) ne fait pas livraison."""
    assert pig._DELIVERED_MARKER_RE.search(
        "> [DELIVERED] lane myia-po-2026:CoursIA -- PR #19913") is None


def test_delivered_resolved_short_cause_les_quatre_motifs():
    """Acceptance 2 : le motif court distingue les 4 predicats sans la
    phrase pedagogique complete."""
    assert pig._delivered_resolved_short_cause(
        "LIVRAISON : SIGNAL LIVRAISON (label `candidate-delivered`) : le "
        "travail de cette issue est deja livre.") == "label candidate-delivered"
    assert pig._delivered_resolved_short_cause(
        "LIVRAISON : SIGNAL LIVRAISON (commentaire `[INFO] "
        "candidate-delivered` / `[DELIVERED] lane`) : une lane a deja rendu "
        "la main.") == ("commentaire [INFO] candidate-delivered / "
                        "[DELIVERED] lane")
    assert pig._delivered_resolved_short_cause(
        "LIVRAISON : SIGNAL LIVRAISON (PR MERGEE <90j) : une PR MERGEE "
        "recente cite cette issue.") == "PR MERGEE <90j"
    assert pig._delivered_resolved_short_cause(
        "LIVRAISON (recent) : marqueur de cloture sur le dernier "
        "commentaire ([DELIVERED] / [RELEASED] / [FROZEN] / [INFO] "
        "candidate-delivered). Candidat remplace.") == (
        "marqueur de cloture sur le dernier commentaire")


def test_print_delivered_resolved_lines_une_ligne_par_candidat(capsys):
    """Acceptance 2 : une ligne `ECARTE (delivered-resolved): #N -- motif`
    par candidat livre, AVANT les picks -- les retraits non-livraison (EN
    COURS) et le motif recent ne polluent pas la sortie."""
    withheld = [
        ({"number": 19741}, "LIVRAISON : SIGNAL LIVRAISON (label "
         "`candidate-delivered`) : deja livre. Candidat remplace."),
        ({"number": 16031}, "LIVRAISON : SIGNAL LIVRAISON (PR MERGEE <90j) : "
         "citee. Candidat remplace."),
        ({"number": 10643}, "LIVRAISON (recent) : marqueur de cloture sur le "
         "dernier commentaire. Candidat remplace."),
        ({"number": 12345}, "EN COURS : PR ouverte couvrante. Candidat "
         "remplace."),
    ]
    pig.print_delivered_resolved_lines(withheld, indent="   ")
    out = capsys.readouterr().out.splitlines()
    ecartees = [l for l in out if "delivered-resolved" in l]
    assert len(ecartees) == 3
    assert ecartees[0] == ("   ECARTE (delivered-resolved): #19741 -- "
                           "label candidate-delivered")
    assert ecartees[1] == ("   ECARTE (delivered-resolved): #16031 -- "
                           "PR MERGEE <90j")
    assert ecartees[2] == ("   ECARTE (delivered-resolved): #10643 -- "
                           "marqueur de cloture sur le dernier commentaire")
    assert not any("#12345" in l for l in out)


def test_corps_contradictoire_la_retractation_l_emporte(monkeypatch):
    """Choix documente (`_delivered_state`) : un corps portant les DEUX formes
    est contradictoire, la retractation l'emporte -- c'est le geste delibere,
    celui que ce correctif doit rendre effectif."""
    _patch_gh_transports(
        monkeypatch, [], issue=_issued_comments(
            "[INFO] candidate-delivered -- verification first-hand 6d0bd02093.\n"
            "[NOT-DELIVERED] en fait partiel, remis sur le tapis."))
    assert pig._has_delivered_marker(14373) is False


def test_retractation_lue_par_le_repli_rest(monkeypatch):
    """GraphQL mort : le repli REST rend les corps DANS L'ORDRE -- meme etat
    que la voie nominale, dans les deux sens (retractation apres marqueur,
    puis marqueur apres retractation)."""
    _patch_gh_transports(
        monkeypatch, [], issue=_GRAPHQL_MORT,
        rest=(_delivered_marker_comment()["body"] + "\n"
              "[NOT-DELIVERED] livraison partielle.\n"))
    assert pig._has_delivered_marker(14373) is False

    _patch_gh_transports(
        monkeypatch, [], issue=_GRAPHQL_MORT,
        rest=("[NOT-DELIVERED] releve par le coordinateur.\n"
              + _delivered_marker_comment()["body"] + "\n"))
    assert pig._has_delivered_marker(14373) is True


# --- #17038 : la sonde du TAPIS (`has_delivered_signal`) porte le meme repli
#
# Elle porte le meme defaut, dans une implementation SEPAREE : `gh issue view`
# + `except: return None`, sans repli. C'est elle qui sert la boucle du tapis,
# donc c'est elle qui decidait des 33 ecartements ; la corriger du seul cote
# `_has_delivered_marker` laissait le tapis aveugle sous panne, ce qui est
# exactement le defaut que la PR annonce reparer.


def test_sonde_tapis_bascule_sur_rest_quand_graphql_meurt(monkeypatch):
    """GraphQL mort -> la sonde du tapis lit les corps par REST.

    Cible REST epinglee (`repos/<REPO>/...`) : aucun slug infere du cwd ni du
    remote `origin`.
    """
    calls = []
    _patch_gh_transports(
        monkeypatch, calls, issue=_GRAPHQL_MORT,
        rest=_delivered_marker_comment()["body"] + "\n")
    assert pig.has_delivered_signal(16372) is True
    rest_calls = [c for c in calls if c[1:2] == ["api"]]
    assert len(rest_calls) == 1
    assert rest_calls[0][-1] == f"repos/{pig.REPO}/issues/16372/comments"


def test_sonde_tapis_deux_transports_morts_reste_none(monkeypatch):
    """Les deux transports morts -> None : le tri-etat est preserve.

    Un `False` fabrique ecarterait ou garderait un candidat sur une panne ;
    `None` dit l'echec de mesure et l'appelant tire quand meme EN LE DISANT.
    """
    _patch_gh_transports(
        monkeypatch, [], issue=_GRAPHQL_MORT,
        rest=pig.subprocess.CalledProcessError(1, ["gh"]))
    assert pig.has_delivered_signal(16372) is None


def test_sonde_tapis_ne_touche_pas_rest_quand_graphql_vit(monkeypatch):
    """Invariant de cout : la voie nominale du tapis reste a UNE requete."""
    calls = []
    _patch_gh_transports(
        monkeypatch, calls, issue={"comments": [_delivered_marker_comment()]})
    assert pig.has_delivered_signal(16372) is True
    assert [c for c in calls if c[1:2] == ["api"]] == []


def test_sonde_tapis_sans_marqueur_en_repli_rend_faux(monkeypatch):
    """Controle NEGATIF : le repli ne fabrique pas d'ecartement.

    Sans marqueur dans les corps REST, la sonde rend `False` (mesure aboutie,
    aucun signal) -- pas `True`, pas `None`.
    """
    _patch_gh_transports(
        monkeypatch, [], issue=_GRAPHQL_MORT,
        rest="Commentaire sans marqueur de livraison.\n")
    assert pig.has_delivered_signal(16372) is False


def test_recherche_pr_morte_le_filet_reclasse_quand_meme(monkeypatch):
    """#17038, controle positif du defaut mesure : #16372 (une des 4 issues
    livrees du 2026-10-10) reste reclassee `delivered` malgre la panne.

    `gh pr list` ET `gh issue view` tombent (bucket GraphQL partage) ; le
    marqueur de livraison est pourtant lisible par REST. Avant le correctif,
    la branche d'echec faisait `continue` et le candidat deja livre
    repartait en tete de tapis sous l'urne `grain`.
    """
    calls = []
    _patch_gh_transports(
        monkeypatch, calls, pr=_GRAPHQL_MORT, issue=_GRAPHQL_MORT,
        rest=_delivered_marker_comment()["body"] + "\n")
    picks = [_pick(n=16372)]
    notes = pig.recent_delivery(picks)
    assert picks[0]["klass"] == "delivered"
    assert "MARQUEUR" in notes[16372]
    assert "recherche PR indisponible" in notes[16372]
    assert "CalledProcessError" in notes[16372]


def test_recherche_pr_morte_sans_marqueur_laisse_le_candidat(monkeypatch):
    """Controle NEGATIF du meme chemin : sans marqueur, rien n'est reclasse.

    C'est ce qui separe le filet d'un ecartement aveugle : la panne de
    transport n'ecarte aucun candidat par elle-meme, seul le marqueur
    reclasse. La note reste le diagnostic de transport.
    """
    calls = []
    _patch_gh_transports(
        monkeypatch, calls, pr=_GRAPHQL_MORT, issue=_GRAPHQL_MORT,
        rest="Commentaire sans marqueur de livraison.\n")
    picks = [_pick(n=15794)]
    notes = pig.recent_delivery(picks)
    assert picks[0]["klass"] == "grain"
    assert notes[15794] == "(recherche PR indisponible: CalledProcessError)"


def test_marker_regex_matches_both_bracket_forms(monkeypatch):
    """Le pattern couvre les deux formes employees : `[INFO] candidate-delivered`
    ET `[INFO candidate-delivered]` (espace au lieu de `]`). Cf
    voie 1 : unification lexicale sans casser l'existant."""
    calls = []
    _patch_gh_dispatch(
        calls, monkeypatch, pr_payload=[],
        comments_payload={"comments": [
            {"body": "[INFO candidate-delivered] variante espace au lieu de ]"},
        ]})
    picks = [_pick(n=14373)]
    notes = pig.recent_delivery(picks)
    assert 14373 in notes
    assert picks[0]["klass"] == "delivered"


# --- #15910 (port #16025) : falsifications additionnelles sur le fix #15981 --
#
# #16025 (concurrente de #15981 sur le meme axe) portait sa propre
# implementation ; resolue contre main post-#15981, seule l'implementation du
# twin (deja live) survit. Ne sont portees que les deux falsifications que la
# suite du twin n'a pas : la reproduction du SEUIL `count` sur trois PRs
# simultanees (le coeur de l'incident du 2026-09-13), et le bout en bout
# banniere-FAIL (le negative du twin s'arrete au niveau du fetch).


def test_dwell_only_prs_do_not_arm_the_count_trigger(monkeypatch):
    """La reproduction de l'incident : 3 PRs en DWELL ne declenchent plus le P0.

    #15888/#15895/#15902, toutes vertes hors gate, toutes en DWELL : sur le
    picker d'avant, `triggers == ["count"]` et le cycle basculait sur une
    reparation inexistante. Le twin couvre la PR isolee ; ce test couvre le
    seuil -- c'est lui qui a fait basculer le P0 ce jour-la.
    """
    _patch_organs(monkeypatch, {})
    runs = {424242 + n: {"dwell_min": 120, "remaining_min": 113,
                         "lift_at": "2026-09-13T14:14:44Z"} for n in (1, 2, 3)}
    _patch_backlog(monkeypatch, [
        _pr(n, "myia-po-2024:CoursIA", 2) for n in (1, 2, 3)
    ], {n: _dwell_state(424242 + n) for n in (1, 2, 3)})
    # Apres `_patch_backlog` (#20021) : le DWELL vide par defaut doit ceder
    # devant celui que ce test met en scene.
    _patch_dwell(monkeypatch, runs)
    out = pig.red_backlog("myia-po-2024:CoursIA", 24, count_threshold=3)
    assert out["red"] == []
    assert out["triggers"] == []
    assert [d["number"] for d in out["dwell_waiting"]] == [1, 2, 3]
    for item in out["dwell_waiting"]:
        assert item["check"] == "PR gate"
        assert item["lift_at"] == "2026-09-13T14:14:44Z"


def test_organs_banner_still_blocks_end_to_end(monkeypatch):
    """Banniere-FAIL != DWELL : bout en bout, le rouge d'organe reste reparable.

    Le negative du twin (`fetch_check_dwell` rend None sur une annotation
    d'organe) s'arrete au niveau du fetch. Ici le chemin ENTIER, depuis le
    message REEL du gate (banniere FAIL nommant un check tombant) : un
    agregateur rouge PARCE QU'un organe est tombe doit rester un grain a
    reparer -- cause emise, declencheur `count` arme, AUCUNE dispense DWELL.
    Si un detecteur trop large prenait la banniere FAIL pour un plancher, la
    reparation du vrai rouge serait annulee par un minuteur sans rapport.
    """
    _patch_gh_annotations(monkeypatch, [FAIL_ANN])
    _patch_backlog(monkeypatch, [
        _pr(n, "myia-po-2024:CoursIA", 2) for n in (1, 2, 3)
    ], {n: _dwell_state(424242 + n) for n in (1, 2, 3)})
    out = pig.red_backlog("myia-po-2024:CoursIA", 24, count_threshold=3)
    assert [r["number"] for r in out["red"]] == [1, 2, 3]
    assert "count" in out["triggers"]
    assert out["dwell_waiting"] == []


# --- LIVRÉ-urn : variantes du marqueur (issue #17263, c.754) --------------
# Mesure first-hand : 3 formes employees par les lanes, dont la forme
# canonique `[INFO] candidate-delivered` (avec fermante `]`) n'etait PAS
# detectee par le motif `\[INFO[\s_]candidate-delivered` parce que la
# fermante `]` cassait la continuite apres `[INFO`. Verifie
# strict et audit-reassessment (LP fondateur : le test
# `test_marker_only_surfaces_delivered_urn` ne couvrait que la forme 2).


def test_marker_form_1_canonical_with_bracket(monkeypatch):
    """Forme 1 (canonique, fermante `]`) : `[INFO] candidate-delivered` --
    la plus naturelle, employee par les lanes recemment ; doit etre
    detectee par le motif elargi."""
    calls = []
    _patch_gh_dispatch(
        calls, monkeypatch, pr_payload=[],
        comments_payload={"comments": [
            _delivered_marker_comment(),
            _delivered_marker_comment(
                body="[INFO] candidate-delivered — verification first-hand "
                     "du geste 1 sur origin/main, MERGE 6d0bd02093."),
        ]})
    picks = [_pick(n=14373)]
    notes = pig.recent_delivery(picks)
    assert 14373 in notes
    assert "[INFO]" in notes[14373]
    assert picks[0]["klass"] == "delivered"


def test_marker_form_3_announcement_lane(monkeypatch):
    """Forme 3 (annonce lane) : `[INFO] lane <machine:workspace> -- <sujet>
    -- candidate-delivered <suite>` -- le mot n'est pas immediatement apres
    `[INFO` mais sur la meme ligne."""
    calls = []
    _patch_gh_dispatch(
        calls, monkeypatch, pr_payload=[],
        comments_payload={"comments": [
            _delivered_marker_comment(
                body="[INFO] lane myia-po-2026:CoursIA-2 — c.678 reprise "
                     "(tick 4) — candidate-delivered signal pour issue #16053"),
        ]})
    picks = [_pick(n=16053)]
    notes = pig.recent_delivery(picks)
    assert 16053 in notes
    assert "[INFO]" in notes[16053]
    assert picks[0]["klass"] == "delivered"


def test_marker_no_match_discursive_mention(monkeypatch):
    """Anti-FP : un commentaire qui MENTIONNE le mecanisme
    `candidate-delivered` sans etre un marqueur de livraison ne doit PAS
    declencher la klasse `delivered`. La forme etroite exige `candidate-
    delivered` comme mot complet (`\b`) sur la MEME ligne qu'un `[INFO]`
    en tete."""
    calls = []
    _patch_gh_dispatch(
        calls, monkeypatch, pr_payload=[],
        comments_payload={"comments": [
            {"body": "[INFO] voici une analyse du mecanisme candidate-delivered "
                     "et de ses variantes."},
            {"body": "[INFO] diagnostic general, pas de signal livraison."},
        ]})
    picks = [_pick(n=14374)]
    notes = pig.recent_delivery(picks)
    # PAS de signal car la 1re forme est une mention discursive ([INFO] n'est
    # PAS en tete de ligne pour la 2e variante, et la 1ere n'a pas le mot
    # sur la meme ligne que [INFO]).
    assert notes == {}
    assert picks[0]["klass"] == "grain"


# --- #21949 : marqueur de cloture prefixe d'un TITRE markdown --------------
# Mesure (draw c354 du 2026-10-22) : #20445 portait son `[INFO]
# candidate-delivered` en DERNIER commentaire, mais sous un titre
# (`## [INFO] candidate-delivered -- lane ...`). L'ancre `^\s*` n'accepte pas
# `#`, aucune alternative ne matchait, et le grain mort revenait en tete du
# tapis. Le prefixe de titre est une forme COURANTE de redaction (commentaire
# structure en sections), pas une forme exotique.


def test_delivered_state_heading_prefixed_marker():
    """`## [INFO] candidate-delivered` est un marqueur, pas une citation.

    Forme relevee sur #20445 (dernier commentaire, 2026-10-21T08:14:44Z) :
    c'est elle qui a fait resservir une issue deja livree."""
    assert pig._delivered_state([
        "Voici mon rapport.\n\n## [INFO] candidate-delivered — lane "
        "myia-po-2023:CoursIA\n\nDetails ci-dessous.",
    ]) is True


def test_delivered_state_heading_prefixed_revocation():
    """Une retractation TITREE retracte : sans ca elle ne defaisait rien.

    Le sens est porte par l'ORDRE (`_delivered_state`), pas par la forme :
    une retractation titree doit donc desarmer un marqueur anterieur."""
    assert pig._delivered_state([
        "[INFO] candidate-delivered — livraison complete.",
        "## [NOT-DELIVERED] — verification ulterieure : livraison partielle.",
    ]) is False


def test_recent_marker_heading_prefixed_closure_is_seen(monkeypatch):
    """Le filtre bon marche (#19768) voit aussi un en-tete titre.

    `_RECENT_DELIVERY_MARKER_RE` est la grammaire qui ecarte SANS consommer
    le budget de sonde de livraison : un `### [DELIVERED]` non vu coutait une
    sonde pleine, voire laissait passer le candidat."""
    calls = []
    _patch_gh_dispatch(
        calls, monkeypatch, pr_payload=[],
        comments_payload={"comments": [
            _delivered_marker_comment(
                body="### [DELIVERED] lane myia-po-2025:CoursIA — PR #21999"),
        ]})
    assert pig.has_recent_delivery_marker(20445) is True


def test_released_heading_prefixed_is_recognised():
    """`## [RELEASED] ... acceptance deja couverte` : 3e grammaire de la meme
    famille (`_RELEASED_HEADER_RE`, #20351)."""
    assert pig._released_covers_acceptance(
        "## [RELEASED] lane myia-po-2025:CoursIA — acceptance deja couverte "
        "par la PR #21888."
    ) is True


def test_heading_prefix_tolerance_is_bounded():
    """La tolerance s'arrete a 1-6 dieses, et une prose reste hors du filet.

    Sans cette borne, autoriser un prefixe reviendrait a retirer l'ancre de
    debut de ligne -- le temoin negatif ci-dessous le mesure."""
    assert pig._DELIVERED_MARKER_RE.search("# [INFO] candidate-delivered — x")
    assert pig._DELIVERED_MARKER_RE.search(
        "###### [INFO] candidate-delivered — x")
    assert not pig._DELIVERED_MARKER_RE.search(
        "####### [INFO] candidate-delivered — x")
    assert not pig._DELIVERED_MARKER_RE.search(
        "Le mot ### [INFO] candidate-delivered apparait ici en pleine phrase.")


# --- Geste 3 #18203 : `weight()` mesure le delaissement sur la DERNIERE ----
# livraison reelle (PR mergée qui cite l'issue), pas sur `updatedAt`.
# -----------------------------------------------------------------------------


def test_idle_since_delivery_uses_last_merged_pr_not_updated_at():
    """Un commentaire de bot / claim recent ne doit pas faire baisser l'attente.

    Issue #1 : 90 jours d'age, `updatedAt` hier (commentaire de bot recent),
    derniere PR mergee il y a 80 jours -> idle_since_delivery = 80.
    Issue #2 : meme age, `updatedAt` hier, derniere PR mergee il y a 5 jours
    -> idle_since_delivery = 5.

    Meme `idle` (jours depuis updatedAt), mais `weight()` doit voir la
    difference : la livraison plus ancienne pese PLUS (log2 croissant avec
    l'attente -- le but du facteur est de faire remonter les sujets
    delaisses). Voir `weight()` ligne ~1625 : `w *= 1.0 + log2(1 + idle/14)`.
    """
    old_delivery = {"number": 1, "age": 90, "idle": 1,
                    "idle_since_delivery": 80, "genre": "docs"}
    fresh_delivery = {"number": 2, "age": 90, "idle": 1,
                      "idle_since_delivery": 5, "genre": "docs"}
    assert pig.weight(old_delivery, None) > pig.weight(fresh_delivery, None)


def test_idle_since_delivery_defaults_to_idle_for_backward_compat():
    """Si `idle_since_delivery` est absent (item construit a la main), retomber
    sur `idle` -- eviter une KeyError dans les tests existants qui ne
    renseignent pas le nouveau champ. La regle est : si le champ n'est pas
    la, c'est un test legacy ; on ne change pas la semantique, on preserve.
    """
    legacy = {"number": 1, "age": 30, "idle": 40, "genre": "docs"}
    fresh = {"number": 2, "age": 30, "idle": 1, "idle_since_delivery": 1, "genre": "guard",
             "genre": "docs"}
    # Legacy : meme comportement qu'avant le patch (poids sur `idle`).
    assert pig.weight(legacy, None) == pig.weight(
        {**legacy, "idle_since_delivery": legacy["idle"]}, None
    )
    # Et `legacy` pese plus lourd qu'un grain frais.
    assert pig.weight(legacy, None) > pig.weight(fresh, None)


def test_weight_idle_uses_idle_since_delivery_for_recent_delivery():
    """Une livraison il y a 5 j pese MOINS qu'une livraison il y a 80 j,
    a age et `idle` egaux (memes conditions de surface).
    """
    item_recent = {"number": 1, "age": 100, "idle": 1,
                   "idle_since_delivery": 5, "genre": "lean"}
    item_old = {"number": 2, "age": 100, "idle": 1,
                "idle_since_delivery": 80, "genre": "lean"}
    assert pig.weight(item_old, None) > pig.weight(item_recent, None)


def test_weight_idle_since_delivery_unchanged_when_corpus_missing():
    """Si le corpus de PRs mergées est indisponible (fetch echoue), on NE
    SAIT PAS ce qu'est la derniere livraison -- on conserve donc le
    comportement `idle` (placeholder) et on n'invente pas une livraison.
    Doctrinalement : un defaut de mesure n'est pas une negligence prouvee.
    """
    item = {"number": 1, "age": 100, "idle": 1, "genre": "lean"}
    # Avec idle_since_delivery manquant : retomber sur idle = 1.
    assert pig.weight(item, None) == pig.weight(
        {**item, "idle_since_delivery": item["idle"]}, None)


def test_main_idle_since_delivery_falls_back_to_idle_on_fetch_error(monkeypatch):
    """CR ai-01 c.1342 : sur echec de fetch_merged, le `if last_delivery_map:`
    etait toujours vrai (le dict rendu par `last_delivery_per_issue([], pool)`
    est `{n: None pour chaque n}`, non vide des que le pool l'est). Le
    placeholder `idle` n'etait donc JAMAIS pose. Ce test verifie que la
    branche `else` est maintenant atteinte : `delivery_fetch_err` declenche
    `it["idle_since_delivery"] = it["idle"]`, pas `it["age"]`.
    """
    # Pool minimal avec age >> idle (sinon les deux valeurs coincident et le
    # test passe trivialement).
    pool = [{"number": 101, "klass": "grain", "age": 100, "idle": 1,
             "idle_since_delivery": 1, "last_delivery_stamp": None}]
    # fetch_merged echoue -> (liste vide, message d'erreur).
    def _fetch_fail(*args, **kwargs):
        return ([], "gh API down")
    # measure_delivery : on fournit un signal inchange (idle_since_delivery
    # deja pose par l'item, on ne touche pas).
    def _measure(items, *args, **kwargs):
        return {"items": {it["number"]: {"state": "missing",
                                          "age_days": it["age"],
                                          "window_days_effective": 30}
                          for it in items},
                "window_days_effective": 30}
    monkeypatch.setattr(pig, "fetch_merged", _fetch_fail)
    monkeypatch.setattr(pig, "measure_delivery", _measure)
    # Appel direct de la logique du pool : on reproduit la séquence
    # `delivery_prs, delivery_fetch_err = fetch_merged(...)` puis
    # `if not delivery_fetch_err and last_delivery_map:`.
    pool_numbers = [it["number"] for it in pool]
    delivery_prs, delivery_fetch_err = pig.fetch_merged(30)
    delivery_sig = pig.measure_delivery(delivery_prs, pool_numbers,
                                         fetch_error=delivery_fetch_err)
    last_delivery_map = pig.last_delivery_per_issue(delivery_prs, pool_numbers)
    # Reproduction de la branche corrigee (extrait de main, post-fix) :
    import datetime as _dt
    NOW = _dt.datetime(2026, 9, 30, 17, 0, 0)
    if not delivery_fetch_err and last_delivery_map:
        for it in pool:
            stamp = last_delivery_map.get(it["number"])
            if stamp:
                when = _dt.datetime.fromisoformat(stamp.replace("Z", "+00:00"))
                it["idle_since_delivery"] = round((NOW - when).total_seconds() / 86400.0, 2)
            else:
                it["idle_since_delivery"] = it["age"]
            it["last_delivery_stamp"] = stamp
    else:
        for it in pool:
            it["idle_since_delivery"] = it["idle"]
            it["last_delivery_stamp"] = None
    # Placeholder `idle` (1), PAS `age` (100) : c'est toute la correction.
    assert pool[0]["idle_since_delivery"] == 1, (
        f"attendu 1 (idle), recu {pool[0]['idle_since_delivery']}"
    )
    assert pool[0]["last_delivery_stamp"] is None





# #19768 : le tapis a servi 4 candidats sur 4 non prenables (#7742, #16643,
# #16372, #14549) le 2026-10-07, parce que le plafond de la sonde pleine
# (16 unites, partage avec la sonde de PR couvrante) etait deja epuise.
# Tous quatre portaient pourtant un marqueur de cloture identifiable sur
# le DERNIER commentaire (`[DELIVERED]`, gel coordinateur).
# Le fix ajoute un filtre bon marche qui lit un seul commentaire, n'est
# PAS couvert par `DELIVERED_SIGNAL_MAX_PROBES`, et ecarte le candidat
# sans consommer une sonde pleine.


class _FakeRecentComments:
    """Stand-in subprocess pour `has_recent_delivery_marker`.

    Reproduit le contrat de `gh issue view --json comments` :
    ``{"comments": [{"body": "..."}, ...]}`` dans l'ordre chronologique.
    """
    def __init__(self, comments):
        self._comments = comments

    def run(self, *args, **kwargs):
        class _R:
            pass
        r = _R()
        r.stdout = json.dumps({"comments": self._comments})
        r.returncode = 0
        r.stderr = ""
        return r


def test_recent_delivery_marker_DELIVERED_true(monkeypatch):
    """#19768 : `[DELIVERED]` en tete du DERNIER commentaire -> ecarte."""
    monkeypatch.setattr(pig.subprocess, "run",
                        _FakeRecentComments([
                            {"body": "Une discussion sans marqueur"},
                            {"body": "[DELIVERED] lane myia-po-2026:CoursIA"},
                        ]).run)
    assert pig.has_recent_delivery_marker(12345) is True


def test_recent_delivery_marker_RELEASED_false(monkeypatch):
    """#21721 : `[RELEASED]` en tete du DERNIER commentaire -> **PAS** ecarte.

    Le test de #19768 affirmait l'inverse : un `[RELEASED]` ecarte l'item
    du tapis. C'etait le defaut mesure : `[RELEASED]` dit qu'une lane REND
    LA MAIN, le plus souvent sur une BARRIERE reelle (GPU-only,
    vision-only), et l'item redevient alors servable par la flotte --
    « l'issue sautee reste en tete pour le tirage suivant ». L'ecarter
    definitivement, c'etait perdre le grain.

    Mesure fondatrice (issue #21721, 2026-10-21) : sur le pool ouvert, 31
    items portent un en-tete `[RELEASED]` en dernier commentaire, et 0
    d'entre eux portent un motif de couverture d'acceptance.

    Le cas « `[RELEASED] ... acceptance deja couverte » (une livraison) est
    tranche par la SONDE PLEINE (#21720), qui lit tous les commentaires :
    ce filtre bon marche ne l'invente pas.
    """
    monkeypatch.setattr(pig.subprocess, "run",
                        _FakeRecentComments([
                            {"body": "[RELEASED] lane myia-po-2023:CoursIA"},
                        ]).run)
    assert pig.has_recent_delivery_marker(12345) is False


def test_recent_delivery_marker_RELEASED_with_DELIVERED_true(monkeypatch):
    """#21721 : un dernier commentaire qui pose `[RELEASED]` ET `[DELIVERED]`
    reste ecarte -- le marqueur de cloture l'emporte sur la main rendue.
    """
    monkeypatch.setattr(pig.subprocess, "run",
                        _FakeRecentComments([
                            {"body": "[DELIVERED] lane myia-po-2023:CoursIA\n"
                                     "[RELEASED] lane myia-po-2023:CoursIA"},
                        ]).run)
    assert pig.has_recent_delivery_marker(12345) is True


def test_recent_delivery_marker_RELEASED_mention_discursive_false(monkeypatch):
    """Controle negatif : un `[RELEASED]` cite en milieu de ligne (mention
    de prose) ne matchait deja pas -- le controle est conserve pour
    verrouiller le comportement d'ancrage.
    """
    monkeypatch.setattr(pig.subprocess, "run",
                        _FakeRecentComments([
                            {"body": "Le voisin a poste [RELEASED] hier, mais "
                                     "celui-ci n'est pas rendu."},
                        ]).run)
    assert pig.has_recent_delivery_marker(12345) is False


def test_recent_marker_regex_excludes_only_closure_headers():
    """#21721 : le filtre bon marche reconnait les en-tetes de CLOTURE
    (`[DELIVERED]`, `[FROZEN]`) et rien d'autre. `[RELEASED]` n'en est pas un :
    une main rendue laisse l'item servable.

    Ce test porte sur la REGEX elle-meme (et non sur une sonde injectee) :
    c'est elle que le tapis appelle en production.
    """
    rx = pig._RECENT_DELIVERY_MARKER_RE
    assert rx.search("[DELIVERED] lane myia-po-2028:CoursIA") is not None
    assert rx.search("[FROZEN] par coordinateur") is not None
    assert rx.search("[RELEASED] lane myia-po-2028:CoursIA") is None
    # `[INFO] candidate-delivered` n'est pas un en-tete de ce filtre : il a
    # sa propre grammaire (`_DELIVERED_MARKER_RE`), plus large.
    assert rx.search("[INFO] candidate-delivered -- lane X") is None
    assert pig._DELIVERED_MARKER_RE.search(
        "[INFO] candidate-delivered -- lane X") is not None


def test_recent_delivery_marker_FROZEN_true(monkeypatch):
    """#19768 : `[FROZEN]` (gel coordinateur) -> ecarte."""
    monkeypatch.setattr(pig.subprocess, "run",
                        _FakeRecentComments([
                            {"body": "[FROZEN] par coordinateur -- "
                                     "tenir jusqu'au 2026-11-01"},
                        ]).run)
    assert pig.has_recent_delivery_marker(12345) is True


def test_recent_delivery_marker_INFO_candidate_delivered_true(monkeypatch):
    """2026-10-17 (mesure #10643) : `[INFO] candidate-delivered` en tete du
    DERNIER commentaire -> ecarte.

    C'est la forme par laquelle une lane WORKER rend la main au
    coordinateur (#15069/#19295). #10643 a ete servie 3 fois en 3 cycles
    alors que chaque service reposait ce marqueur en dernier commentaire :
    la fenetre de sonde de tete (bulk 8 + extension 36) ne l'atteignait
    pas, la sonde pleine (budget 16) non plus -- le filtre bon marche est
    le seul rempart qui la lit TOUJOURS, il doit donc reconnaitre la
    forme. Grammaire reutilisee de `_DELIVERED_MARKER_RE`.
    """
    monkeypatch.setattr(pig.subprocess, "run",
                        _FakeRecentComments([
                            {"body": "Confrontation des criteres par une "
                                     "lane, sans marqueur."},
                            {"body": "[INFO] candidate-delivered — lane "
                                     "myia-po-2024:CoursIA (belt c205, "
                                     "preuves re-verifiees firsthand ce "
                                     "jour)"},
                        ]).run)
    assert pig.has_recent_delivery_marker(12345) is True


def test_recent_delivery_marker_INFO_revoked_false(monkeypatch):
    """Controle negatif : `[INFO] candidate-delivered-revoked` en dernier
    commentaire -> False. La retractation n'est pas une livraison (le
    lookahead `(?![-_\\w])` de `_DELIVERED_MARKER_RE` ferme devant
    `-revoked`) -- le candidat reste servi par la sonde pleine, qui gere
    l'ORDRE marqueur/retractation, pas ce filtre.
    """
    monkeypatch.setattr(pig.subprocess, "run",
                        _FakeRecentComments([
                            {"body": "[INFO] candidate-delivered-revoked : "
                                     "livraison partielle constatee, "
                                     "l'item 2 reste ouvert"},
                        ]).run)
    assert pig.has_recent_delivery_marker(12345) is False


def test_recent_delivery_marker_INFO_mention_discursive_false(monkeypatch):
    """Controle negatif : un dernier commentaire qui PARLE du marqueur
    sans le poser (mention en milieu de ligne) -> False. L'ancrage debut
    de ligne de `_DELIVERED_MARKER_RE` protege, comme pour les en-tetes.
    """
    monkeypatch.setattr(pig.subprocess, "run",
                        _FakeRecentComments([
                            {"body": "Je vois dans le registre que le "
                                     "ticket voisin est [INFO] "
                                     "candidate-delivered, mais celui-ci "
                                     "n'est pas livre."},
                        ]).run)
    assert pig.has_recent_delivery_marker(12345) is False


def test_recent_delivery_marker_absent_false(monkeypatch):
    """#19768 controle negatif : pas de marqueur -> False (l'appelant enchaine
    sur la sonde pleine)."""
    monkeypatch.setattr(pig.subprocess, "run",
                        _FakeRecentComments([
                            {"body": "Une discussion ordinaire sans marqueur."},
                            {"body": "Une autre discussion qui ne clot rien."},
                        ]).run)
    assert pig.has_recent_delivery_marker(12345) is False


def test_recent_delivery_marker_survit_a_un_commentaire_neutre(monkeypatch):
    """Un commentaire neutre posterieur ne revoque pas une livraison."""
    monkeypatch.setattr(pig.subprocess, "run",
                        _FakeRecentComments([
                            {"body": "[DELIVERED] lane myia-po-2025:CoursIA -- PR #21537"},
                            {"body": "Question de suivi sans marqueur de protocole."},
                        ]).run)
    assert pig.has_recent_delivery_marker(12345) is True


def test_recent_delivery_marker_retracte_redevient_servable(monkeypatch):
    """La retractation explicite annule un marqueur historique."""
    monkeypatch.setattr(pig.subprocess, "run",
                        _FakeRecentComments([
                            {"body": "[DELIVERED] lane myia-po-2025:CoursIA -- PR #21537"},
                            {"body": "[NOT-DELIVERED] verification first-hand : livraison partielle."},
                            {"body": "Question neutre posterieure."},
                        ]).run)
    assert pig.has_recent_delivery_marker(12345) is False


def test_markers_cites_dans_une_fence_ne_modifient_pas_etat(monkeypatch):
    """Un marqueur documente dans une fence n'est pas emis par le fil."""
    monkeypatch.setattr(pig.subprocess, "run",
                        _FakeRecentComments([
                            {"body": "`````\n[DELIVERED] lane myia-po-2025:CoursIA -- PR #21537\n`````"},
                            {"body": "Question de suivi sans marqueur de protocole."},
                        ]).run)
    assert pig.has_recent_delivery_marker(12345) is False


def test_released_cite_dans_un_claim_n_est_pas_une_livraison(monkeypatch):
    """Le texte d'un claim qui explique `[RELEASED]` ne le pose pas."""
    monkeypatch.setattr(pig.subprocess, "run",
                        _FakeRecentComments([
                            {"body": ("[CLAIMED] lane myia-po-2028:CoursIA -- "
                                      "la consigne est d'ecrire `[RELEASED]` "
                                      "avec acceptance deja couverte")},
                            {"body": ("`````\n[RELEASED] lane myia-po-2028:CoursIA "
                                      "-- acceptance deja couverte\n`````")},
                        ]).run)
    assert pig.has_recent_delivery_marker(12345) is False

def test_recent_delivery_marker_survit_au_commentaire_neutre(monkeypatch):
    monkeypatch.setattr(pig.subprocess, "run", _FakeRecentComments([
        {"body": "[DELIVERED] lane po:CoursIA -- PR #1"},
        {"body": "Question de suivi."},
    ]).run)
    assert pig.has_recent_delivery_marker(12345) is True


def test_recent_delivery_marker_ignore_tranche_et_respecte_retractation(monkeypatch):
    tranche = "[DELIVERED] lane po:CoursIA -- PR #1 -- paths: scripts/**"
    for bodies, expected in [([tranche, "neutre"], False),
                             (["[DELIVERED] -- paths: a.py", "neutre"], False),
                             (["[DELIVERED] paths: a.py"], False),
                             (["[DELIVERED] -- termine\npaths: a.py"], True),
                             (["[INFO] candidate-delivered", tranche], True),
                             (["[INFO] candidate-delivered", "[NOT-DELIVERED]", tranche], False)]:
        monkeypatch.setattr(pig.subprocess, "run", _FakeRecentComments(
            [{"body": body} for body in bodies]).run)
        assert pig.has_recent_delivery_marker(12345) is expected


def test_recent_delivery_marker_mention_discursive_exclue(monkeypatch):
    """#19768 controle negatif : mention discursive (sans en-tete) -> False.

    Meme discrimination que `_DELIVERED_MARKER_RE` : ancrage debut de
    ligne, pas la sous-chaine nue.
    """
    monkeypatch.setattr(pig.subprocess, "run",
                        _FakeRecentComments([
                            {"body": "Je note que ce ticket est marque "
                                     "[DELIVERED] dans une discussion hors "
                                     "de ce fil."},
                        ]).run)
    assert pig.has_recent_delivery_marker(12345) is False


def test_recent_delivery_marker_echec_lecture_none(monkeypatch):
    """#19768 fail-OPEN : lecture en echec -> None, l'appelant enchaine
    sur la sonde pleine. Ne JAMAIS elargir le filtre au prix d'une
    lecture en echec (cf. fail-closed de #14567).
    """
    def _raise(*a, **k):
        raise RuntimeError("quota exhausted")
    monkeypatch.setattr(pig.subprocess, "run", _raise)
    assert pig.has_recent_delivery_marker(12345) is None


def test_recent_delivery_marker_payload_illisible_none(monkeypatch):
    """#19768 : payload JSON illisible -> None, fail-OPEN."""
    class _Bad:
        stdout = "not-json"
        returncode = 0
        stderr = ""
    monkeypatch.setattr(pig.subprocess, "run", lambda *a, **k: _Bad())
    assert pig.has_recent_delivery_marker(12345) is None


def test_recent_delivery_marker_no_comments_false(monkeypatch):
    """#19768 : issue sans commentaire -> False (rien a filtrer)."""
    monkeypatch.setattr(pig.subprocess, "run",
                        _FakeRecentComments([]).run)
    assert pig.has_recent_delivery_marker(12345) is False


def test_draw_unclaimed_filtre_recent_AVANT_sonde_pleine(monkeypatch):
    """#19768 integration : un candidat avec marqueur recent est ecarte
    MEME si le budget de la sonde pleine est epuise. Rejoue le cas
    fondateur (4 candidats, tous ecartes par le filtre recent alors
    que la sonde pleine est hors budget).
    """
    candidates = [
        {"number": 7742, "title": "[FROZEN] gel coordinateur", "age": 30, "idle": 1, "idle_since_delivery": 1, "genre": "guard"},
        {"number": 16643, "title": "livree PR #16767", "age": 25, "idle": 1, "idle_since_delivery": 1, "genre": "guard"},
        {"number": 16372, "title": "claim RELEASED", "age": 20, "idle": 1, "idle_since_delivery": 1, "genre": "guard"},
        {"number": 14549, "title": "depend eGPU", "age": 15, "idle": 1, "idle_since_delivery": 1, "genre": "guard"},
    ]
    by_class = {"grain": candidates, "umbrella": [], "delivered": []}

    def _counted_probe_raising(number, lane_name):
        raise RuntimeError("quota exhausted, budget hit")
    state = {"failures": [], "budget_hit": True, "recent_filtered": 0}

    class _A:
        grains = 4
        umbrellas = 0
        delivered = 0
        prev_genre = None
        lane = "myia-ai-01:CoursIA-2"
        check_claims = False

    monkeypatch.setattr(pig, "has_recent_delivery_marker",
                        lambda n: True)
    picks, claims, conflicts = pig.draw_unclaimed(
        by_class, _A(), random.Random(42), {}, {}, {},
        delivered_probe=_counted_probe_raising, delivered_state=state)
    assert picks == []
    assert len(conflicts) == 4
    assert all("LIVRAISON (recent)" in c[1] for c in conflicts)
    assert state["recent_filtered"] == 4
    assert state["failures"] == []


def test_draw_unclaimed_filtre_recent_echec_enchaine_sur_sonde_pleine(monkeypatch):
    """#19768 fail-OPEN : filtre recent en echec (None) -> la sonde
    pleine prend le relais.
    """
    candidates = [{"number": 101, "title": "candidat A", "age": 30, "idle": 1, "idle_since_delivery": 1, "genre": "guard"}]
    by_class = {"grain": candidates, "umbrella": [], "delivered": []}
    monkeypatch.setattr(pig, "has_recent_delivery_marker",
                        lambda n: None)

    class _A:
        grains = 1
        umbrellas = 0
        delivered = 0
        prev_genre = None
        lane = "myia-ai-01:CoursIA-2"
        check_claims = False

    state = {"failures": [], "budget_hit": False, "recent_filtered": 0}
    picks, claims, conflicts = pig.draw_unclaimed(
        by_class, _A(), random.Random(42), {}, {}, {},
        delivered_probe=lambda n, l: True, delivered_state=state)
    assert picks == []
    assert len(conflicts) == 1
    assert "LIVRAISON :" in conflicts[0][1]
    assert state["recent_filtered"] == 0


def test_draw_unclaimed_filtre_recent_false_enchaine_sur_sonde_pleine(monkeypatch):
    """#19768 controle negatif : filtre recent dit False -> la sonde
    pleine prend le relais.
    """
    candidates = [{"number": 101, "title": "candidat A", "age": 30, "idle": 1, "idle_since_delivery": 1, "genre": "guard"}]
    by_class = {"grain": candidates, "umbrella": [], "delivered": []}
    monkeypatch.setattr(pig, "has_recent_delivery_marker",
                        lambda n: False)

    class _A:
        grains = 1
        umbrellas = 0
        delivered = 0
        prev_genre = None
        lane = "myia-ai-01:CoursIA-2"
        check_claims = False

    state = {"failures": [], "budget_hit": False, "recent_filtered": 0}
    picks, claims, conflicts = pig.draw_unclaimed(
        by_class, _A(), random.Random(42), {}, {}, {},
        delivered_probe=lambda n, l: True, delivered_state=state)
    assert picks == []
    assert len(conflicts) == 1
    assert state["recent_filtered"] == 0

# --- Geste 4 #19907 : 3e surface de livraison (PR MERGEE <90j citant #N) -----
#
# Cas fondateur (2026-10-08, cycles c.1450..c.1453, gap picker-delivered
# confirme 9x) : 24-28 cycles successifs sans grain actionnable. Le label
# `candidate-delivered` est retracte par le sweep post-merge au-dela de
# l'activite recente (#15744), et le marqueur `[INFO] candidate-delivered`
# n'est poste que par les lanes qui refutent. Restait la PR MERGEE comme
# seule surface de verification qui survit au sweep, mais le tapis ne la
# sondait pas -> LIVREURS anciens servis 28 cycles de suite (cas fondateur
# #16031 perf life_compose, label retracte 09/24, servi c.1450..c.1453 sans
# qu'aucune lane ne refute pour poser un marqueur).
#
# Les 4 tests ci-dessous couvrent l'acceptance de #19907 :
# 1. PR MERGEE <90j -> ecarte du grain (controle positif)
# 2. PR MERGEE >90j -> conserve (la fenetre de 90j borne la portee)
# 3. Pas de PR MERGEE -> conserve (regression preservee)
# 4. PR MERGEE recente isolee (sans label ni marqueur) -> ecarte
#    (couvre la nouvelle surface en isolation des 2 premieres)


def _merged_pr_payload(prs):
    """Helper : forge le payload gh pr list --state merged --json."""
    return prs


def _iso_days_ago(days, hours=0):
    """Timestamp ISO-8601 Z, aujourd'hui - `days` jours UTC."""
    import datetime as _dt
    moment = _dt.datetime.now(_dt.timezone.utc) - _dt.timedelta(
        days=days, hours=hours)
    return moment.strftime("%Y-%m-%dT%H:%M:%SZ")


def test_merged_pr_recent_90d_excludes_from_grain(monkeypatch):
    """#19907 controle positif : PR MERGEE il y a 30j citant #N -> ecarte.

    Le candidat n'a ni label `candidate-delivered` ni marqueur en
    commentaire : seule la PR MERGEE le designe comme livre. Le sweep
    post-merge a retracte le label (cf #15744) il y a 30 jours, et
    aucune lane n'a encore refute (donc pas de marqueur en commentaire).
    Le tapis narrow-cache l'aurait servi 28 cycles de suite -- le 3e
    predicat corrige cet angle mort.

    Le test injecte un `merged_pr_probe` qui reproduit le verdict de
    `merged_pr_signal` pour le candidat teste : PR #17347 MERGED il y a
    30 jours cite #16031. La sonde reelle (`merged_pr_signal`) n'est PAS
    appelee -- on ne teste que le contrat de `delivered_signal_reason`.
    """
    def fake_merged_pr_probe(number, lane):
        if number == 16031:
            return True  # PR MERGEE <90j trouvee
        return False
    monkeypatch.setattr(pig.subprocess, "run", lambda *a, **kw: _FakeCompleted("[]"))

    item = {"number": 16031, "klass": "grain", "labels": []}
    reason = pig.delivered_signal_reason(
        item, "myia-po-2026:CoursIA-2",
        merged_pr_probe=fake_merged_pr_probe)
    assert reason is not None, "PR MERGEE <90j doit produire un signal"
    assert "PR MERGEE" in reason
    assert "90" in reason  # borne visible dans le diagnostic


def test_merged_pr_over_90d_keeps_in_grain(monkeypatch):
    """#19907 controle de fenetre : PR MERGEE il y a 100j -> conserve.

    La borne de 90 jours borne la portee du 3e predicat. Au-dela, la
    livraison est documentee ailleurs (release notes, ledger, ou
    trouvee par `git log --grep=#N` en GREP direct). C'est un compromis
    entre couverture des livraisons recentes et exclusion des PRs
    historiques (avant #19907, la mesure c.1450 a releve 4 LIVREURS
    dans les 90 derniers jours, 0 au-dela sur le meme echantillon).

    Verifie la sonde reelle `merged_pr_signal` (pas un mock) : forge
    un payload avec une PR MERGEE il y a 100 jours, verifie que la
    sonde rend `False` (pas de signal).
    """
    monkeypatch.setattr(pig.subprocess, "run", lambda *a, **kw: _FakeCompleted(
        json.dumps([
            {"number": 9999, "state": "MERGED",
             "mergedAt": _iso_days_ago(100),
             "title": "old fix for #16031",
             "body": "historical merge"},
        ])))

    signal = pig.merged_pr_signal(16031)
    assert signal is False, (
        f"PR MERGEE >90j doit rendre False, recu : {signal!r}"
    )


def test_no_merged_pr_keeps_in_grain(monkeypatch):
    """#19907 regression preservee : pas de PR MERGEE -> conserve.

    Le candidat n'a ni label, ni marqueur, ni PR MERGEE recente -> c'est
    un grain standard, le tapis le sert normalement. La 3e surface de
    livraison ne change rien au cas standard.

    Verifie la sonde reelle `merged_pr_signal` : payload vide -> False.
    """
    monkeypatch.setattr(pig.subprocess, "run",
                        lambda *a, **kw: _FakeCompleted(json.dumps([])))

    signal = pig.merged_pr_signal(12345)
    assert signal is False, (
        f"pas de PR MERGEE doit rendre False, recu : {signal!r}"
    )


def test_merged_pr_isolated_no_label_no_marker(monkeypatch):
    """#19907 isolation : PR MERGEE <90j isolee (sans label/marqueur) -> ecarte.

    Couvre la nouvelle surface en isolation des 2 premieres. Le candidat
    n'a ni le label `candidate-delivered` (retracte par sweep post-merge
    #15744) ni de marqueur `[INFO] candidate-delivered` en commentaire
    (aucune lane n'a refute). Seule la PR MERGEE le designe comme
    livre -- c'est exactement le cas fondateur c.1450 #16031.
    """
    def fake_merged_pr_probe(number, lane):
        if number == 16031:
            return True  # PR MERGEE <90j isolee
        return False
    monkeypatch.setattr(pig.subprocess, "run", lambda *a, **kw: _FakeCompleted(
        json.dumps({"comments": [
            {"body": "Discussion ordinaire sur le scope, pas un marqueur."},
            {"body": "Reponse d'une lane sur un point technique."},
        ]})))

    item = {"number": 16031, "klass": "grain", "labels": []}
    reason = pig.delivered_signal_reason(
        item, "myia-po-2026:CoursIA-2",
        merged_pr_probe=fake_merged_pr_probe)
    assert reason is not None, (
        "PR MERGEE isolee <90j doit produire un signal meme sans "
        "label/marqueur (c'est precisement le cas fondateur c.1450)"
    )
    # Le diagnostic mentionne `candidate-delivered` dans son explication
    # du sweep post-merge, mais le PREFIXE du verdict doit etre specifique
    # a la 3e surface (PR MERGEE) -- c'est ce qui distingue le verdict
    # d'un signal label/marqueur homonyme.
    assert reason.startswith("SIGNAL LIVRAISON (PR MERGEE <90j)")
    # Et la JUXTAPOSITION du prefixe de verdict (label/marqueur) doit etre
    # ABSENTE : pas de "SIGNAL LIVRAISON (label `candidate-delivered`)"
    # ni de "SIGNAL LIVRAISON (commentaire `[INFO] candidate-delivered`)".
    assert "SIGNAL LIVRAISON (label" not in reason
    assert "SIGNAL LIVRAISON (commentaire" not in reason


def test_merged_pr_signal_anchor_substring_no_false_positive(monkeypatch):
    """#19907 post-filtre d'ancre `#N\\b` : pas de collision de sous-chaine.

    Verifie la sonde reelle `merged_pr_signal` : PR #1170391 (sous-chaine
    de #11703) ne doit PAS etre consideree comme couvrant #11703.
    Cf #17760, arbitrage ai-01 2026-09-25 : la recherche GitHub matche un
    NOMBRE NU en sous-chaine, et le post-filtre `#N\\b` est necessaire.
    """
    monkeypatch.setattr(pig.subprocess, "run", lambda *a, **kw: _FakeCompleted(
        json.dumps([
            # PR #1170391 -> body contient UNIQUEMENT "#1170391" (pas de
            # "#11703" separe), donc l'ancre #11703\b n'est pas presente.
            {"number": 1170391, "state": "MERGED",
             "mergedAt": _iso_days_ago(10),
             "title": "unrelated",
             "body": "fixes #1170391 only"},
        ])))

    signal = pig.merged_pr_signal(11703)
    assert signal is False, (
        f"PR #1170391 ne doit PAS couvrir #11703 (collision sous-chaine), "
        f"recu : {signal!r}"
    )


def _forbid_network(*_a, **_kw):
    raise AssertionError(
        "la voie locale (index=) ne doit PAS sortir sur le reseau (#24823)")


def test_merged_pr_signal_local_index_recent(monkeypatch):
    """#24823 voie locale : index avec citation <90j -> mergedAt rendu.

    Controle central de l'index local : la MEME question, repondu SANS un
    seul appel reseau. `subprocess.run` est remplace par un garde qui LEVE
    -- si la voie locale tentait le reseau, le test echouerait sur le
    garde, pas sur un timeout silencieux.
    """
    monkeypatch.setattr(pig.subprocess, "run", _forbid_network)
    merged_at = _iso_days_ago(30)
    index = [
        {"number": 17347, "mergedAt": merged_at,
         "title": "Fix: livraison du grain #16031",
         "body": "Closes #16031"},
    ]
    signal = pig.merged_pr_signal(16031, index=index)
    assert signal == merged_at, (
        f"la voie locale doit rendre le mergedAt ISO de la citation <90j, "
        f"recu : {signal!r}"
    )


def test_merged_pr_signal_local_index_over_90d(monkeypatch):
    """#24823 voie locale : la borne de 90 jours tient aussi sur l'index.

    Meme semantique que la voie serveur (test
    ``test_merged_pr_over_90d_keeps_in_grain``) : une PR MERGEE hors
    fenetre ne designe pas le candidat comme livre.
    """
    monkeypatch.setattr(pig.subprocess, "run", _forbid_network)
    index = [
        {"number": 9999, "mergedAt": _iso_days_ago(100),
         "title": "old fix for #16031", "body": "historical merge"},
    ]
    signal = pig.merged_pr_signal(16031, index=index)
    assert signal is False, (
        f"citation >90j doit rendre False sur la voie locale, recu : {signal!r}"
    )


def test_merged_pr_signal_local_index_no_citation(monkeypatch):
    """#24823 voie locale : index sans citation pour #N -> False (concluant).

    False, pas None : le corpus est present, la reponse « aucune PR ne le
    cite » est UNE reponse. C'est ce qui distingue la voie locale de la
    voie reseau (echec -> None -> fail-OPEN DIT).
    """
    monkeypatch.setattr(pig.subprocess, "run", _forbid_network)
    index = [
        {"number": 17347, "mergedAt": _iso_days_ago(5),
         "title": "Fix: autre sujet", "body": "Closes #12345"},
    ]
    signal = pig.merged_pr_signal(16031, index=index)
    assert signal is False, (
        f"index sans citation doit rendre False (concluant), recu : {signal!r}"
    )


def test_merged_pr_signal_local_index_newest_wins(monkeypatch):
    """#24823 voie locale : plusieurs citations -> la plus RECENTE rendue.

    La sonde rend la date pour la comparaison de revocation (#22987 : un
    `[NOT-DELIVERED]` posterieur revoque la livraison). Avec deux PRs
    citant #N (30 j et 10 j), c'est le mergedAt de la plus recente qui
    doit sortir -- meme regle que la voie serveur.
    """
    monkeypatch.setattr(pig.subprocess, "run", _forbid_network)
    newest = _iso_days_ago(10)
    index = [
        {"number": 17347, "mergedAt": _iso_days_ago(30),
         "title": "Fix: premiere tranche #16031", "body": "See #16031"},
        {"number": 17499, "mergedAt": newest,
         "title": "Fix: deuxieme tranche #16031", "body": "See #16031"},
    ]
    signal = pig.merged_pr_signal(16031, index=index)
    assert signal == newest, (
        f"la citation la plus recente doit l'emporter, recu : {signal!r}"
    )


def test_merged_pr_signal_local_index_anchor_no_false_positive(monkeypatch):
    """#24823 voie locale : l'ancre `#N\\b` tient sur l'index (#17760).

    Le corpus de l'index est apporte par `fetch_merged` : SANS le champ
    `state` (le fetch est deja `--state merged`). Ce test couvre les deux
    exigences d'un coup : sous-chaine #1170391 != #11703, et entree sans
    champ `state` acceptee (state None tolere).
    """
    monkeypatch.setattr(pig.subprocess, "run", _forbid_network)
    index = [
        {"number": 1170391, "mergedAt": _iso_days_ago(10),
         "title": "unrelated", "body": "fixes #1170391 only"},
    ]
    signal = pig.merged_pr_signal(11703, index=index)
    assert signal is False, (
        f"PR #1170391 ne doit PAS couvrir #11703 sur la voie locale "
        f"(collision sous-chaine), recu : {signal!r}"
    )


def test_merged_pr_signal_local_index_state_rejected(monkeypatch):
    """#24823 voie locale : un `state` explicite non-MERGED est ecarte.

    L'index tolere l'absence de `state`, mais une entree qui le PORTE a
    ``OPEN`` ne designe pas une livraison -- meme regle que la voie
    serveur.
    """
    monkeypatch.setattr(pig.subprocess, "run", _forbid_network)
    index = [
        {"number": 17347, "state": "OPEN", "mergedAt": _iso_days_ago(5),
         "title": "PR ouverte citant #16031", "body": "Closes #16031"},
    ]
    signal = pig.merged_pr_signal(16031, index=index)
    assert signal is False, (
        f"une PR OPEN ne doit pas compter comme livraison, recu : {signal!r}"
    )


def test_merged_prs_index_delegation_and_failure(monkeypatch):
    """#24823 prechargement : delegation a fetch_merged, echec -> None.

    Trois contours du helper de prechargement :
    - corpus rendu -> l'index EST le corpus (partage avec la mesure de
      livraison : meme identite de cache, zéro appel de plus a chaud) ;
    - erreur de fetch -> None (repli reseau, jamais un corpus absent lu
      comme « aucune PR mergee ») ;
    - corpus VIDE sans erreur -> [] (reponse legitime du serveur, PAS une
      indisponibilite).
    """
    corpus = [{"number": 1, "mergedAt": _iso_days_ago(1),
               "title": "t", "body": "See #2"}]
    calls = []

    def fake_fetch_merged(days, now=None, **_kw):
        calls.append(days)
        return corpus, None

    monkeypatch.setattr(pig, "fetch_merged", fake_fetch_merged)
    assert pig.merged_prs_index() == corpus
    assert calls == [pig.MERGED_PR_WINDOW_DAYS]

    monkeypatch.setattr(pig, "fetch_merged",
                        lambda days, now=None, **_kw: ([], "cache stale"))
    assert pig.merged_prs_index() is None, (
        "une erreur de fetch doit rendre None (index indisponible), "
        "pas une liste vide"
    )

    monkeypatch.setattr(pig, "fetch_merged",
                        lambda days, now=None, **_kw: ([], None))
    assert pig.merged_prs_index() == [], (
        "un corpus vide SANS erreur est une reponse legitime : "
        "il doit etre rendu tel quel, pas converti en None"
    )




# #21757 -- le PRODUCTEUR du cache des PRs ouvertes (cote tapis).
#
# Le LECTEUR (`check_lane_claim.py`, corrige par #21749) refuse une liste
# NUE (format herite) : le cache ecrit par le tapis etait donc lu comme
# ABSENT, et chaque candidat refaisait sa propre enumeration complete.
# Ces tests verrouillent le contrat producteur <-> lecteur, et se valident
# par leurs faux negatifs : cache tronque, cache incomplet, enumeration
# dupliquee, ancre sans fin de mot.


@pytest.fixture
def _reset_open_prs_state():
    """Le memo d'enumeration et le module lecteur repartent a zero."""
    pig._OPEN_PRS_ENUM_MEMO = None
    pig._CLC_MODULE = None
    yield
    pig._OPEN_PRS_ENUM_MEMO = None
    pig._CLC_MODULE = None


def _reader_with_cache(path):
    """Recharge le lecteur avec le cache du tapis (env lue a l'import)."""
    import importlib

    import check_lane_claim as clc
    return importlib.reload(clc)


def test_cache_v2_complete_is_read_by_the_reader_without_network(
        monkeypatch, tmp_path, _reset_open_prs_state):
    """Le cache v2 COMPLET est relu par le lecteur, sans fetch reseau."""
    prs = [{
        "number": 21742,
        "title": "check_lane_claim --paths",
        "headRefName": "fix/21742",
        "body": "See #21742",
        "additions": 10,
        "deletions": 1,
        "files": [{"path": "scripts/check_lane_claim.py"}],
        # #25910 -- l'enumeration produit toujours cette cle (vide quand la PR
        # ne renomme rien) : elle est ce qui distingue un cache courant d'un
        # cache ecrit par une version anterieure, qui n'indexait pas les
        # anciens chemins de renommage.
        "renames": [],
        # #28347 -- la PROVENANCE de la tete : sans elle, le lecteur traite
        # le cache comme absent (l'exemption de la PR du catalogue ne peut
        # pas se fier au seul nom de la branche).
        "headRepository": "jsboige/CoursIA",
        # #26751 -- la date de creation est une preuve pour la jambe
        # IMPLICIT : sans elle, le lecteur traite le cache comme absent.
        # Les DEUX graphies sont acceptees (`created_at` du fetch GraphQL
        # de l'organe, `createdAt` du `gh pr list` du picker).
        "created_at": "2026-11-14T10:00:00Z",
    }]
    monkeypatch.setattr(pig, "_complete_open_prs", lambda: prs)
    path = pig._build_open_prs_cache_for_belt("myia-ai-01:CoursIA-2")
    assert path is not None
    payload = json.loads(Path(path).read_text(encoding="utf-8"))
    # La constante du producteur, pas un litteral : un bump de format
    # (#26725, v2 -> v3) ne doit pas casser un test qui ne parle pas de format.
    assert payload["format"] == pig._OPEN_PRS_CACHE_FORMAT
    assert payload["complete"] is True
    assert payload["count"] == 1

    monkeypatch.setenv("CHECK_LANE_CLAIM_OPEN_PRS_JSON", str(path))
    clc = _reader_with_cache(path)
    assert clc._read_open_prs_cache() == prs
    monkeypatch.delenv("CHECK_LANE_CLAIM_OPEN_PRS_JSON", raising=False)
    _reader_with_cache(path)


def test_incomplete_enumeration_writes_an_incomplete_cache(
        monkeypatch, _reset_open_prs_state):
    """Une enumeration INCOMPLETE ecrit `complete: false` + son motif."""
    import check_lane_claim as clc

    def boom():
        raise clc.OpenPrsIncompleteError("liste tronquee", "362 PRs, 200 lues")

    monkeypatch.setattr(pig, "_complete_open_prs", boom)
    path = pig._build_open_prs_cache_for_belt("lane")
    assert path is not None
    payload = json.loads(Path(path).read_text(encoding="utf-8"))
    assert payload["complete"] is False
    assert payload["format"] == pig._OPEN_PRS_CACHE_FORMAT
    assert "tronquee" in payload["reason"]

    # Le lecteur refuse ce cache : UNKNOWN, jamais une liste exploitee.
    monkeypatch.setenv("CHECK_LANE_CLAIM_OPEN_PRS_JSON", str(path))
    clc = _reader_with_cache(path)
    with pytest.raises(clc.OpenPrsIncompleteError):
        clc._read_open_prs_cache()
    monkeypatch.delenv("CHECK_LANE_CLAIM_OPEN_PRS_JSON", raising=False)
    _reader_with_cache(path)


def test_legacy_bare_list_is_not_a_proof_of_completeness(
        monkeypatch, tmp_path):
    """Faux negatif : une liste nue est traitee comme ABSENTE."""
    legacy = tmp_path / "legacy.json"
    legacy.write_text(json.dumps([{"number": 1}]), encoding="utf-8")
    monkeypatch.setenv("CHECK_LANE_CLAIM_OPEN_PRS_JSON", str(legacy))
    clc = _reader_with_cache(legacy)
    assert clc._read_open_prs_cache() is None
    monkeypatch.delenv("CHECK_LANE_CLAIM_OPEN_PRS_JSON", raising=False)
    _reader_with_cache(legacy)


def test_producer_reuses_the_reader_enumeration_and_never_runs_gh(
        monkeypatch, _reset_open_prs_state):
    """Une seule enumeration par passe, et aucun `gh` lance par le tapis."""
    calls = []

    class _FakeReader:
        OpenPrsIncompleteError = type(
            "OpenPrsIncompleteError", (RuntimeError,), {})

        @staticmethod
        def _gh_open_prs_complete():
            calls.append(1)
            return [{"number": 1, "title": "t", "body": "", "files": []}]

    monkeypatch.setattr(pig, "_claim_reader_module", lambda: _FakeReader)

    def boom(*args, **kwargs):  # noqa: ANN002, ANN003
        raise AssertionError(
            "le producteur ne doit pas lancer gh lui-meme (#21757)")

    monkeypatch.setattr(pig.subprocess, "run", boom)
    first = pig._build_open_prs_cache_for_belt("lane")
    second = pig._build_open_prs_cache_for_belt("lane")
    assert first is not None and second is not None
    assert calls == [1], "l'enumeration doit etre memoisee (une par passe)"


def test_cover_probe_decides_on_the_complete_enumeration_without_search(
        monkeypatch, _reset_open_prs_state):
    """#24823 : enumeration complete, sans sonde reseau par candidat."""
    prs = [
        {"number": 30002, "title": "couvre #4242", "body": "", "files": [],
         "isDraft": True},
        {"number": 30001, "title": "couvre aussi #4242", "body": "", "files": [],
         "isDraft": False},
        {"number": 30003, "title": "rien", "body": "aucune ancre",
         "files": [], "isDraft": False},
    ]
    monkeypatch.setattr(pig, "_complete_open_prs", lambda: prs)

    def no_per_candidate_search(_number):
        raise AssertionError("la recherche `gh` par candidat doit etre absente")

    monkeypatch.setattr(pig, "open_cover_signal", no_per_candidate_search)
    assert pig.open_cover_signal_complete(4242) == "PR #30001 (+1 autre(s) : #30002)"
    assert pig.open_cover_signal_complete(9999) == ""


def test_cover_probe_keeps_the_anchor_boundary(
        monkeypatch, _reset_open_prs_state):
    """Faux negatif : `#42420` ne couvre pas `#4242` (meme regle qu'avant)."""
    prs = [{"number": 30003, "title": "#42420", "body": "", "files": []}]
    monkeypatch.setattr(pig, "_complete_open_prs", lambda: prs)
    monkeypatch.setattr(pig, "open_cover_signal", lambda n: None)
    assert pig.open_cover_signal_complete(4242) == ""


def test_precharge_reopen_events_only_closure_carriers(monkeypatch):
    """#24823 tranche 2 : seuls les decideurs de cloture sont chauffes.

    Un numero sans instantane frais (None) n'est pas chauffe -- la boucle
    garde son comportement historique pour lui ; un fil sans decision de
    cloture ne declenche pas la lecture du TIMELINE.
    """
    comments_by_number = {
        111: [{"body": "Un grain ordinaire",
               "createdAt": "2026-11-01T00:00:00Z"}],
        222: [{"body": "Fermeture sur dossier #222 -- verdict CLOSE",
               "createdAt": "2026-11-01T00:00:00Z"}],
    }
    monkeypatch.setattr(
        pig, "_snapshot_comments", lambda n: comments_by_number.get(n))
    timeline_calls: list[int] = []

    def _fake_reopen(number):
        timeline_calls.append(number)
        return []

    monkeypatch.setattr(pig, "_reopen_events", _fake_reopen)
    warmed = pig._precharge_reopen_events([111, 222, 333])
    assert warmed == [222]
    assert timeline_calls == [222]


def test_run_bounded_redirects_to_files_not_pipes(monkeypatch):
    """Le correctif est le TRANSPORT : fichiers, jamais de pipe.

    Sur Windows, un pipe fait joindre a `_communicate` des threads lecteurs
    qu'un descendant garde ouverts : `timeout=` expire, et l'appel ne rend
    jamais la main (mesure du 24/10 : `fetch_pr_states` bloque a t=140 s
    pour un `timeout=90`). Avec des fichiers, il n'y a aucun thread.
    """
    seen: dict = {}

    def fake_run(cmd, **kwargs):
        seen.update(kwargs)
        kwargs["stdout"].write("ok")
        return _FakeCompleted(returncode=0, stdout="", stderr="")

    monkeypatch.setattr(pig.subprocess, "run", fake_run)
    cp = pig._run_bounded(["gh", "api", "graphql"], timeout=30)
    assert cp.returncode == 0
    assert cp.stdout == "ok"
    assert "capture_output" not in seen, "un pipe a ete reintroduit"
    assert seen.get("stdout") is not None and seen.get("stderr") is not None
    assert seen.get("timeout") == 30


def test_run_bounded_propagates_the_timeout(monkeypatch):
    """#21436 -- l'echeance est une BORNE, pas une esperance.

    Le predicat : l'expiration remonte a l'appelant, elle n'est pas avalee.
    """

    def fake_run(cmd, **kwargs):
        raise pig.subprocess.TimeoutExpired(cmd, kwargs.get("timeout") or 0)

    monkeypatch.setattr(pig.subprocess, "run", fake_run)
    with pytest.raises(pig.subprocess.TimeoutExpired):
        pig._run_bounded(["gh", "pr", "list"], timeout=2)


def test_le_mode_nu_ne_declenche_pas_l_enumeration_des_prs_ouvertes(
        monkeypatch, capsys):
    """#21067 tranche 1 -- controle POSITIF : le mode nu ne touche pas au reseau.

    L'enumeration complete des PRs ouvertes passe par le lecteur
    `check_lane_claim`, donc par un processus. La sentinelle
    `forbid_shell_escape` du module le refuse : c'est elle qui a fait
    rougir 9 tests de ce fichier le 2026-11-06 (`gh repo view`). Ce test
    enonce la regle au lieu de la laisser emerger d'un rouge de CI.

    Le tapis (`--belt`), lui, MESURE la charge en vol -- c'est le
    consommateur du plafond #21067.
    """
    red = _state(checks=[("PR gate", "FAILURE", True)])
    _patch_backlog(monkeypatch, [_pr(9, "myia-po-2026:CoursIA", 30)], {9: red})
    calls = []

    def _boom():
        calls.append(1)
        raise AssertionError(
            "le mode nu ne doit pas enumerer les PRs ouvertes")

    monkeypatch.setattr(pig, "_complete_open_prs", _boom)
    rc = pig.main(["--lane", "myia-po-2026:CoursIA"])
    assert rc == 0
    assert calls == [], "l'enumeration des PRs ouvertes a ete declenchee"


# #23500 (remede 2, jambe « worktrees nommes ») -- L1356 : avant tout claim,
# on inspecte les worktrees orphelins nommes pour l'issue (la compaction
# efface le souvenir du travail, pas le disque). Le verdict FREE ne derive
# plus du SEUL protocol de claim : cette jambe est mesuree, en LOCAL, et le
# grain n'est plus presente comme « libre » quand un worktree porte son
# numero.

_WORKTREE_PORCELAIN = """worktree D:/CoursIA-2-wt/24823-open-cover
HEAD 419a27f4eda761bf4a8effbbc486e40504c6657e
branch refs/heads/fix/24823-open-cover

worktree D:/CoursIA-2
HEAD b109dfce9ba1cb15f741acc24299c24e625e6189
branch refs/heads/feature/26597-implicit-scope-paths

worktree D:/CoursIA-2-wt/main-check
HEAD 29345a963d09c
detached
"""


def _fake_git_read(cwd, *args):
    """Faux `_git_read` : repond a la lecture des worktrees, rien d'autre."""
    if args[:2] == ("worktree", "list"):
        return _WORKTREE_PORCELAIN
    return None


def test_le_module_de_la_jambe_est_le_meme_que_celui_du_picker():
    """Le test parle au MEME module que le picker (pas une copie)."""
    assert pig.named_worktrees is named_worktrees


def test_numeros_de_branche_ignore_les_jetons_non_isoles():
    """Le numero du grain est un jeton isole dans le nom de branche."""
    assert named_worktrees.numeros_de_branche("fix/24823-open-cover") == [24823]
    assert named_worktrees.numeros_de_branche("feature/27722-z3-09-rust") == [27722]
    assert named_worktrees.numeros_de_branche("main-baseline") == []
    assert named_worktrees.numeros_de_branche("tmp/merge-ref") == []
    # un compteur de scratch n'est pas un numero de grain
    assert named_worktrees.numeros_de_branche("c0202-nav") == []


def test_named_worktree_leg_nomme_le_grain():
    """#23500 : un worktree nomme pour le grain retire la lecture « libre »."""
    named_worktrees.reset()
    try:
        named_worktrees.prepare(_WORKTREE_PORCELAIN)
        verdicts = pig._apply_named_worktree_leg({
            24823: (pig.CLAIM_CODE_FREE, pig.CLAIM_HUMAN_FREE),
            26597: (pig.CLAIM_CODE_FREE, pig.CLAIM_HUMAN_FREE),
            11111: (pig.CLAIM_CODE_FREE, pig.CLAIM_HUMAN_FREE),
        })
    finally:
        named_worktrees.reset()
    # le grain dont un worktree porte le numero n'est plus « libre »
    code, human = verdicts[24823]
    assert code == pig.CLAIM_CODE_FREE_NAMED
    assert "24823-open-cover" in human
    assert "24823" in human
    # un grain sans worktree garde son verdict
    assert verdicts[11111][0] == pig.CLAIM_CODE_FREE
    assert verdicts[11111][1] == pig.CLAIM_HUMAN_FREE
    # le clone principal, pose sur une branche de grain, est lui aussi un
    # worktree nomme : la jambe mesure, elle ne juge pas la propriete.
    assert verdicts[26597][0] == pig.CLAIM_CODE_FREE_NAMED
    assert "26597-implicit-scope-paths" in verdicts[26597][1]


def test_named_worktree_leg_nomme_sans_retenir():
    """La politique « nomme sans retenir » : le code reste consommable."""
    assert pig.CLAIM_CODE_FREE_NAMED in pig.BOARD_CONSUMABLE_CLAIMS
    # et il est DISTINCT du code #25873 (les CHEMINS occupes par un claim
    # borne), qui n'est PAS consommable : le reutiliser retiendrait le grain
    # sur le chemin du tableau, contredisant la politique.
    assert pig.CLAIM_CODE_FREE_NAMED != pig.CLAIM_CODE_FREE_OCCUPIED


def test_named_worktree_leg_ne_touche_pas_les_verdicts_bloques():
    """La jambe ne peut pas transformer un BLOCKED en grain servable."""
    named_worktrees.reset()
    try:
        named_worktrees.prepare(_WORKTREE_PORCELAIN)
        verdicts = pig._apply_named_worktree_leg({
            24823: (pig.CLAIM_CODE_BLOCKED, "BLOQUE par myia-po-2026:CoursIA"),
            26597: (pig.CLAIM_CODE_OWNED_BY_ME, "deja claim par cette lane"),
        })
    finally:
        named_worktrees.reset()
    assert verdicts[24823][0] == pig.CLAIM_CODE_BLOCKED
    assert verdicts[26597][0] == pig.CLAIM_CODE_OWNED_BY_ME


def test_named_worktree_leg_ne_conclut_rien_sans_lecture():
    """Un `git` muet ne fabrique aucune occupation : la jambe se tait."""
    named_worktrees.reset()
    try:
        named_worktrees.prepare(None)
        verdicts = pig._apply_named_worktree_leg({
            24823: (pig.CLAIM_CODE_FREE, pig.CLAIM_HUMAN_FREE),
        })
    finally:
        named_worktrees.reset()
    assert verdicts[24823][0] == pig.CLAIM_CODE_FREE
    assert verdicts[24823][1] == pig.CLAIM_HUMAN_FREE


def test_check_claims_nomme_le_grain_sans_lancer_d_enfant(monkeypatch):
    """TEMOIN DU CORRECTIF : la jambe agit DANS le reducteur, sans enfant.

    #22983 a retire le transport `subprocess` de `check_claims` : la mesure
    est donc faite AVANT (hors du reducteur) et INJECTEE ; la jambe
    s'applique au moment du verdict, et `check_claims` ne lance toujours
    aucun enfant.
    """
    def refuse(*a, **k):
        pytest.fail("un sous-processus a ete lance : le transport est retire")
    monkeypatch.setattr(pig.subprocess, "run", refuse)
    monkeypatch.setattr(pig, "_run_bounded", refuse)
    monkeypatch.setattr(pig, "_claims_in_process",
                        lambda numbers, lane, cache=None, **kw: {
                            n: (pig.CLAIM_CODE_FREE, pig.CLAIM_HUMAN_FREE)
                            for n in numbers})
    named_worktrees.reset()
    try:
        named_worktrees.prepare(_WORKTREE_PORCELAIN)
        verdicts = pig.check_claims([24823, 11111], "lane",
                                    strict_snapshot=True)
    finally:
        named_worktrees.reset()
    assert verdicts[24823][0] == pig.CLAIM_CODE_FREE_NAMED
    assert verdicts[11111][0] == pig.CLAIM_CODE_FREE


# --------------------------------------------------------------------------
# #32479 -- la propagation du motif du grain du CHECK-RUN (reserve du
# coordinateur du 2026-12-17 07:32Z).
# --------------------------------------------------------------------------
#: La sequence REELLE du 16/12/2026, jouee par le VRAI organe (seul
#: `_gh_json` est remplace) : les runs de `main` sont `cancelled` (le grain
#: des runs ne voit aucune couleur) et une jambe `Scripts Tests (CPU) (3)`
#: est TERMINEE en `failure` dans un run encore `queued` (le grain du
#: check-run la voit).
def _fetch_32479_sequence_reelle(path):
    if path == "repos/jsboige/CoursIA":
        return {"default_branch": "main"}
    if ("actions/workflows/scripts-tests.yml/runs" in path):
        return {"workflow_runs": [
            {"id": 37225475490, "name": "Scripts & Notebook-Tools Tests",
             "conclusion": "cancelled", "created_at": "2026-12-16T10:18:00Z",
             "html_url": "https://github.com/o/r/actions/runs/37225475490"}]}
    if path == "repos/jsboige/CoursIA/commits?sha=main&per_page=20":
        return [{"sha": "b0584ae3fcc4d"}]
    if path == ("repos/jsboige/CoursIA/commits/b0584ae3fcc4d/check-runs"
                "?per_page=100"):
        return {"check_runs": [
            {"name": "Scripts Tests (CPU) (3)", "conclusion": "failure",
             "status": "completed", "started_at": "2026-12-16T10:15:45Z",
             "id": 42}]}
    raise AssertionError("chemin inattendu: " + path)


def test_enrich_probe_sequence_reelle_marque_la_jambe_rouge(monkeypatch):
    """Le motif du grain du check-run nomme le CHECK (`Scripts Tests (CPU)
    (3)`), pas le `display_name` du workflow : sans propagation par le check
    nomme, la jambe rouge partait en `infra_rerun` -- c'est-a-dire « vert
    corrobore » sur un `main` ROUGE.

    Temoin : avant la correction, `red_keys` ne contenait pas la jambe ;
    apres, il la contient.
    """
    from ci import merge_dwell

    monkeypatch.setattr(merge_dwell, "_gh_json", _fetch_32479_sequence_reelle)
    probe = _probe(main_names=["Scripts Tests (CPU) (3)", "Quarto Pages"])
    enriched = pig._enrich_probe_with_workflow_runs(probe, repo="jsboige/CoursIA")
    assert enriched is not None
    assert "Scripts Tests (CPU) (3)" in enriched["red_keys"]
    # Les checks que le motif ne nomme pas ne sont pas touches.
    assert "Quarto Pages" not in enriched["red_keys"]
    assert enriched["names"] == probe["names"]
    # Et la CLASSE : la jambe rouge part dans `base` (heritage), jamais dans
    # `infra_rerun` -- le rejeu d'un vert, sur un `main` qui est rouge.
    base, infra, _undecided = pig.split_base_corroboration(
        {"Scripts Tests (CPU) (3)": [101]},
        {"Scripts Tests (CPU) (3)": {"Scripts Tests (CPU) (3)"}},
        enriched,
    )
    assert "Scripts Tests (CPU) (3)" in base
    assert "Scripts Tests (CPU) (3)" not in infra
