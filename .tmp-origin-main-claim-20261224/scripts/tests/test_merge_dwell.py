#!/usr/bin/env python3
"""Tests du plancher de merge (`scripts/ci/merge_dwell.py`, mandat user 2026-09-07).

Ce que ces tests epinglent, par ordre de degat s'ils cassent :

1. **Le plancher refuse vraiment une tete jeune.** Un garde temporel qui rend
   toujours vert est indiscernable d'un garde debranche -- c'est la premiere
   chose a mesurer, avant meme la mise en forme du message.
2. **Le futur n'est pas « tres vieux ».** Une date de committer dans le futur
   (decalage d'horloge, date forgee) rend l'age negatif ; la seule facon de
   transformer ce garde en passe-plat serait de la laisser passer.
3. **Une lecture d'API muette n'est pas une derogation.** `is_waived` sur une
   reponse illisible doit LEVER, jamais renvoyer False silencieusement -- le
   zero propre que le harnais interdit de croire.
4. **Hors contexte de PR, pas de plancher.** Le gate tourne aussi sur
   `workflow_dispatch`, ou son check-run atterrit sur la branche par defaut :
   y appliquer un plancher rougirait `main` sans rien gater.

Run: python -m pytest scripts/tests/test_merge_dwell.py
"""
import os
import shutil
import subprocess
import sys
from datetime import datetime, timedelta, timezone
from pathlib import Path

import pytest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from ci import merge_dwell  # noqa: E402

NOW = datetime(2026, 9, 7, 12, 0, 0, tzinfo=timezone.utc)


# --- 1. le plancher refuse une tete jeune -----------------------------------

def test_tete_jeune_refusee():
    ok, remaining, msg = merge_dwell.evaluate(NOW - timedelta(minutes=5), NOW, 120.0)
    assert ok is False
    assert 114 < remaining <= 115
    assert "reste 115 min" in msg


def test_tete_agee_acceptee():
    ok, remaining, msg = merge_dwell.evaluate(NOW - timedelta(minutes=121), NOW, 120.0)
    assert ok is True
    assert remaining == 0.0
    assert "dwell ecoule" in msg


def test_bord_exact_accepte():
    """A 120 min pile le plancher est ecoule -- un plancher, pas un plafond."""
    ok, _, _ = merge_dwell.evaluate(NOW - timedelta(minutes=120), NOW, 120.0)
    assert ok is True


def test_message_de_refus_nomme_le_geste_de_levee():
    """Le rouge doit dire comment il se leve, sinon il se lit comme un blocage."""
    _, _, msg = merge_dwell.evaluate(NOW - timedelta(minutes=1), NOW, 120.0)
    assert "pr-gate-stale-sweep.yml" in msg
    assert merge_dwell.WAIVER_LABEL in msg


def test_message_de_refus_porte_lheure_de_levee_absolue():
    """#15693 : l'heure de tete ET l'heure de LEVEE. « 101 min » oblige la
    lane a refaire le calcul et l'incite a agir ; un re-push reactionnaire
    remet le plancher a zero depuis la nouvelle tete.

    #16092 : la levee est arrondie au premier `SWEEP_MINUTE:00:00Z`
    strictement posterieur au plancher brut. Tete 11:55 + plancher 120 min
    -> plancher brut 13:55 ; sweep `:07` qui suit = 14:07 (13:07 est
    anterieur a 13:55). C'est l'heure GARANTIE d'un sweep nominal, pas
    l'heure du plancher brut (qui tait que le sweep vient de passer)."""
    ok, _, msg = merge_dwell.evaluate(
        NOW.replace(hour=11, minute=55), NOW, 120.0
    )
    assert ok is False
    assert "tete du 2026-09-07T11:55:00Z" in msg
    assert "2026-09-07T14:07:00Z" in msg, (
        "l'heure de levee, arrondie au sweep :07 strictement postérieur "
        "au plancher brut (11:55+120=13:55 ; sweep suivant = 14:07)"
    )


def test_levee_arrondie_au_sweep_strictement_posterieur():
    """#16092 : quand le plancher brut est juste apres un `:07`, le calcul
    prend le `:07` suivant, pas l'anterieur (qui vient de passer et ne leve
    plus). Tete 11:55 + 10 min -> plancher 12:05 ; sweep anterieur 12:07
    inexistant (apres), 11:07 anterieur a 12:05, donc sweep suivant 12:07.
    """
    ok, _, msg = merge_dwell.evaluate(
        NOW.replace(hour=11, minute=55), NOW, 10.0
    )
    assert ok is False
    assert "2026-09-07T12:07:00Z" in msg


def test_levee_si_plancher_brut_pile_avant_un_sweep():
    """#16092 : tete 11:48 + 20 min -> plancher brut 12:08 ; sweep anterieur
    11:07 (avant), sweep suivant 12:07 STRICTEMENT anterieur ; le troisieme
    candidat suivant 13:07 est le strict-postérieur. Verifie qu'on ne
    selectionne jamais un sweep anterieur au plancher brut, même s'il est
    tres proche."""
    ok, _, msg = merge_dwell.evaluate(
        NOW.replace(hour=11, minute=48), NOW, 20.0
    )
    assert ok is False
    assert "2026-09-07T13:07:00Z" in msg


def test_sweep_minute_constant():
    """La constante `SWEEP_MINUTE` est rattachee au cron
    `pr-gate-stale-sweep.yml:102` (cron: '7 * * * *'). Si le cron bouge,
    elle doit bouger -- le commentaire dans merge_dwell.py porte ce lien."""
    assert merge_dwell.SWEEP_MINUTE == 7


# --- 2. le futur n'est pas « tres vieux » -----------------------------------

def test_tete_dans_le_futur_refusee():
    ok, remaining, _ = merge_dwell.evaluate(NOW + timedelta(minutes=30), NOW, 120.0)
    assert ok is False
    assert remaining > 120.0


# --- derogation et desactivation --------------------------------------------

def test_label_de_derogation_leve_le_plancher():
    ok, _, msg = merge_dwell.evaluate(
        NOW - timedelta(minutes=1), NOW, 120.0, waived=True
    )
    assert ok is True
    assert merge_dwell.WAIVER_LABEL in msg
    # Controle positif de la meme entree SANS derogation : sans lui, un test
    # vert ne distingue pas « le label a leve » de « le plancher ne mord pas ».
    assert merge_dwell.evaluate(NOW - timedelta(minutes=1), NOW, 120.0)[0] is False


def test_dwell_nul_desactive():
    ok, _, _ = merge_dwell.evaluate(NOW - timedelta(minutes=1), NOW, 0.0)
    assert ok is True


# --- 3. une API muette n'est pas une derogation -----------------------------

def test_is_waived_leve_sur_payload_inattendu():
    with pytest.raises(merge_dwell.DwellError):
        merge_dwell.is_waived("o/r", 1, fetch=lambda path: [])


def test_is_waived_lit_le_label():
    payload = {"labels": [{"name": "docs"}, {"name": merge_dwell.WAIVER_LABEL}]}
    assert merge_dwell.is_waived("o/r", 1, fetch=lambda path: payload) is True
    assert merge_dwell.is_waived(
        "o/r", 1, fetch=lambda path: {"labels": [{"name": "docs"}]}
    ) is False


# --- #19069 : un run cancelled ne masque pas le verdict de main --------------

def _runs_fetch(runs, default_branch="main"):
    """fetch factice : sert la branche par defaut, puis les runs donnes."""
    def fetch(path):
        if path == "repos/o/r":
            return {"default_branch": default_branch}
        return {"workflow_runs": runs}
    return fetch


#: Reproduit une fenetre REELLE de main rouge masquee par des cancelled
#: (issue #19069). Sur `main`, le run 37225392464 (`failure`, 18:41:19Z,
#: conclu 18:51:54Z) est suivi de deux runs `cancelled` (18:42:18Z,
#: 18:42:36Z) nes de la concurrence du workflow en passe de merge en rafale.
#: `per_page=1` rendait en tete un `cancelled` sans verdict -- la derogation
#: restait fermee alors que main etait rouge ; le correctif saute les runs
#: sans verdict et ouvre sur 37225392464. (L'API rend les runs du plus
#: recent au plus ancien : cancelled d'abord, le rouge ensuite.)
_CANCELLED_THEN_RED = [
    {"id": 37225475490, "name": "Scripts & Notebook-Tools Tests",
     "conclusion": "cancelled", "created_at": "2026-10-04T18:42:36Z",
     "html_url": "https://github.com/o/r/actions/runs/37225475490"},
    {"id": 37225454684, "name": "Scripts & Notebook-Tools Tests",
     "conclusion": "cancelled", "created_at": "2026-10-04T18:42:18Z",
     "html_url": "https://github.com/o/r/actions/runs/37225454684"},
    {"id": 37225392464, "name": "Scripts & Notebook-Tools Tests",
     "conclusion": "failure", "created_at": "2026-10-04T18:41:19Z",
     "html_url": "https://github.com/o/r/actions/runs/37225392464"},
]


def test_19069_deux_cancelled_puis_failure_la_derogation_souvre():
    motif = merge_dwell._main_red_motif(
        "o/r", fetch=_runs_fetch(_CANCELLED_THEN_RED)
    )
    assert motif is not None
    assert "37225392464" in motif


def test_19069_dernier_run_conclu_vert_ferme_la_derogation():
    runs = _CANCELLED_THEN_RED[:2] + [
        dict(_CANCELLED_THEN_RED[2], conclusion="success")
    ]
    assert merge_dwell._main_red_motif("o/r", fetch=_runs_fetch(runs)) is None


def test_19069_runs_tous_sans_verdict_ferme_la_derogation():
    # Fail-closed : une couleur illisible ne vaut PAS rouge (pas de preuve,
    # pas de derogation) -- le plancher NORMAL continue de mesurer.
    assert merge_dwell._main_red_motif(
        "o/r", fetch=_runs_fetch(_CANCELLED_THEN_RED[:2])
    ) is None


# --- #19180 : un run timed_out sur main est un rouge, pas un run sans verdict -

#: Fenetre de l'issue #19180 : le run le plus recent a epuise son temps
#: (`timed_out`), le precedent etait vert. Avant le correctif, le filtre
#: `success`/`failure` sautait le `timed_out` comme un `cancelled` et
#: remontait jusqu'au vert : main etait declare vert alors qu'il ne l'etait pas.
_TIMED_OUT_THEN_GREEN = [
    {"id": 2002, "name": "Scripts & Notebook-Tools Tests",
     "conclusion": "timed_out", "created_at": "2026-10-05T00:40:00Z",
     "html_url": "https://github.com/o/r/actions/runs/2002"},
    {"id": 2001, "name": "Scripts & Notebook-Tools Tests",
     "conclusion": "success", "created_at": "2026-10-05T00:10:00Z",
     "html_url": "https://github.com/o/r/actions/runs/2001"},
]


def test_19180_timed_out_puis_success_la_derogation_souvre():
    motif = merge_dwell._main_red_motif(
        "o/r", fetch=_runs_fetch(_TIMED_OUT_THEN_GREEN)
    )
    assert motif is not None
    assert "2002" in motif
    assert "timed_out" in motif


def test_19180_startup_failure_compte_aussi_rouge():
    runs = [dict(_TIMED_OUT_THEN_GREEN[0], conclusion="startup_failure"),
            _TIMED_OUT_THEN_GREEN[1]]
    motif = merge_dwell._main_red_motif("o/r", fetch=_runs_fetch(runs))
    assert motif is not None
    assert "startup_failure" in motif


def test_19180_controle_negatif_cancelled_puis_success_reste_vert():
    # Le comportement #19069 ne change pas : un `cancelled` n'a pas de
    # verdict, il se saute, et le vert qui le precede ferme la derogation.
    runs = [dict(_TIMED_OUT_THEN_GREEN[0], conclusion="cancelled"),
            _TIMED_OUT_THEN_GREEN[1]]
    assert merge_dwell._main_red_motif("o/r", fetch=_runs_fetch(runs)) is None


def test_19180_motif_failure_inchange():
    # Le message d'un `failure` ordinaire garde sa forme d'avant #19180.
    motif = merge_dwell._main_red_motif(
        "o/r", fetch=_runs_fetch(_CANCELLED_THEN_RED)
    )
    assert motif == (
        "main rouge: workflow `Scripts & Notebook-Tools Tests` en echec "
        "sur main (run 37225392464)"
    )


def test_head_committed_at_leve_sans_date():
    with pytest.raises(merge_dwell.DwellError):
        merge_dwell.head_committed_at(
            "o/r", "deadbeef", fetch=lambda path: {"commit": {"committer": {}}}
        )


def test_head_committed_at_lit_la_date_du_committer():
    payload = {
        "commit": {
            "author": {"date": "2020-01-01T00:00:00Z"},
            "committer": {"date": "2026-09-07T09:48:43Z"},
        }
    }
    got = merge_dwell.head_committed_at("o/r", "abc", fetch=lambda path: payload)
    assert got == datetime(2026, 9, 7, 9, 48, 43, tzinfo=timezone.utc)


def test_parse_iso8601_refuse_une_date_vide():
    with pytest.raises(merge_dwell.DwellError):
        merge_dwell.parse_iso8601("")


# --- 4. hors contexte de PR, pas de plancher --------------------------------

def test_check_sans_numero_de_pr_ne_gate_rien():
    def boom(path):  # le reseau ne doit meme pas etre touche
        raise AssertionError("aucun appel gh attendu hors contexte de PR")

    ok, msg = merge_dwell.check("o/r", "abc", None, 120.0, fetch=boom)
    assert ok is True
    assert "non applicable" in msg


def test_check_bout_en_bout_refuse_une_tete_jeune():
    def fetch(path):
        if path.startswith("repos/o/r/pulls/"):
            return {"labels": [], "base": {"sha": "ba5e0000"}}
        return {"commit": {"committer": {"date": "2026-09-07T11:55:00Z"}}}

    ok, msg = merge_dwell.check("o/r", "abc", 42, 120.0, now=NOW, fetch=fetch)
    assert ok is False
    assert msg.startswith("tete du 2026-09-07T11:55:00Z")


def test_check_bout_en_bout_accepte_une_tete_agee():
    def fetch(path):
        if path.startswith("repos/o/r/pulls/"):
            return {"labels": [], "base": {"sha": "ba5e0000"}}
        return {"commit": {"committer": {"date": "2026-09-07T09:00:00Z"}}}

    ok, msg = merge_dwell.check("o/r", "abc", 42, 120.0, now=NOW, fetch=fetch)
    assert ok is True
    assert "dwell ecoule" in msg


# --- 5. le message est RELISIBLE par ses consommateurs (#15910) --------------

def test_le_plancher_est_relisible_par_ses_consommateurs():
    """Round-trip emetteur -> lecteur : la forme du message tient des deux cotes.

    Le picker ne peut pas recalculer le plancher (il ne voit que le texte du
    gate) : il lit ce message pour distinguer « ce rouge est un minuteur » de
    « ce rouge est un defaut ». Si la formulation derive d'un cote, le lecteur
    cesse de matcher EN SILENCE et le rouge DWELL redevient un grain dit
    reparable -- ce test echoue a la place, dans le module qui possede la forme.
    """
    ok, remaining, msg = merge_dwell.evaluate(NOW - timedelta(minutes=7), NOW, 120.0)
    assert ok is False
    parsed = merge_dwell.parse_pending_message(msg)
    # #16092 : lift_at est l'heure GARANTIE du balayage :07 posterieur au
    # plancher brut (11:53 + 120 min = 13:53 -> 14:07), pas le plancher brut.
    assert parsed == {"head_at": "2026-09-07T11:53:00Z", "dwell_min": 120,
                      "remaining_min": 113, "lift_at": "2026-09-07T14:07:00Z"}
    assert parsed["remaining_min"] == int(remaining)


def test_controle_negatif_les_autres_verdicts_ne_sont_pas_des_planchers():
    """Les DEUX autres verdicts du gate ne doivent PAS se lire comme un plancher.

    « plancher ecoule » est un rouge qui tombe seul au prochain balayage ;
    « derogation » dit que le plancher ne mord pas. Les confondre avec un
    plancher en cours ferait attendre une PR qui n'attend rien -- et, pire,
    ferait acquitter un rouge que personne ne levera.
    """
    _ok, _rem, ecoule = merge_dwell.evaluate(NOW - timedelta(minutes=200), NOW, 120.0)
    assert merge_dwell.parse_pending_message(ecoule) is None
    _ok, _rem, derogation = merge_dwell.evaluate(
        NOW - timedelta(minutes=5), NOW, 120.0, waived=True)
    assert merge_dwell.parse_pending_message(derogation) is None
    assert merge_dwell.parse_pending_message("") is None
    assert merge_dwell.parse_pending_message("texte etranger") is None


# --- 6. #16149 -- le rafraichissement de base ne re-arme pas le plancher ----

def _commit(sha, date, parents, tree=None):
    payload = {
        "commit": {"committer": {"date": date}},
        "parents": [{"sha": p} for p in parents],
    }
    if tree is not None:
        payload["commit"]["tree"] = {"sha": tree}
    return payload


def _git_proving(auto_tree):
    """Fake run_git dont merge-tree PROUVE l'equivalence : l'auto-merge des
    parents donne exactement `auto_tree` (les objets sont presents, donc le
    merge-base est calculable)."""
    def run_git(args):
        if args[:2] == ["cat-file", "-e"]:
            return 0, ""
        if args[0] == "fetch":
            return 0, ""
        if args[0] == "merge-base":
            return 0, "b0"
        if args[:2] == ["merge-tree", "--write-tree"]:
            return 0, auto_tree + "\n"
        raise AssertionError("git inattendu: " + " ".join(args))
    return run_git


def _git_conflicting():
    """Fake run_git dont merge-tree rend non nul : l'auto-merge CONFLIT -- un
    merge reel n'existe qu'avec une resolution d'auteur."""
    def run_git(args):
        if args[:2] == ["cat-file", "-e"]:
            return 0, ""
        if args[0] == "fetch":
            return 0, ""
        if args[0] == "merge-base":
            return 0, "b0"
        if args[:2] == ["merge-tree", "--write-tree"]:
            return 1, ""
        raise AssertionError("git inattendu: " + " ".join(args))
    return run_git


def _git_absent():
    """Fake run_git dont l'execution meme echoue (git introuvable) : preuve
    indisponible -> fail-closed, jamais d'exemption."""
    def run_git(args):
        raise OSError("git introuvable")
    return run_git


def test_16149_update_branch_ne_re_armed_pas_le_plancher():
    """Critere d'acceptation de l'issue : commit d'auteur T-180 min, puis
    fusion de rafraichissement de base T-1 min (second parent = la base
    elle-meme, arbre PROUVE identique a l'auto-merge) -- le plancher se
    mesure sur l'auteur, donc ecoule."""
    def fetch(path):
        if path == "repos/o/r/pulls/42":
            return {"labels": [], "base": {"sha": "ba5e"}}
        if path == "repos/o/r/commits/m3rg3":
            return _commit(
                "m3rg3", "2026-09-07T11:59:00Z", ["auc0", "ba5e"], tree="7ee0"
            )
        if path == "repos/o/r/commits/auc0":
            return _commit("auc0", "2026-09-07T09:00:00Z", ["r00t"])
        raise AssertionError("chemin inattendu: " + path)

    ok, msg = merge_dwell.check(
        "o/r", "m3rg3", 42, 120.0, now=NOW, fetch=fetch,
        run_git=_git_proving("7ee0"),
    )
    assert ok is True
    assert "2026-09-07T09:00:00Z" in msg, (
        "le plancher doit se mesurer sur le commit d'auteur, pas la fusion"
    )


def test_16149_second_parent_via_compare_behind():
    """Le second parent ancetre DE LOIN de la base (pas d'egalite directe) :
    l'appel compare rend "behind" et la fusion est franchie aussi."""
    def fetch(path):
        if path == "repos/o/r/pulls/42":
            return {"labels": [], "base": {"sha": "ba5e"}}
        if path == "repos/o/r/commits/m3rg3":
            return _commit(
                "m3rg3", "2026-09-07T11:59:00Z", ["auc0", "0ld"], tree="7ee0"
            )
        if path == "repos/o/r/commits/auc0":
            return _commit("auc0", "2026-09-07T08:00:00Z", ["r00t"])
        if path == "repos/o/r/compare/ba5e...0ld":
            return {"status": "behind", "behind_by": 3}
        raise AssertionError("chemin inattendu: " + path)

    ok, msg = merge_dwell.check(
        "o/r", "m3rg3", 42, 120.0, now=NOW, fetch=fetch,
        run_git=_git_proving("7ee0"),
    )
    assert ok is True
    assert "2026-09-07T08:00:00Z" in msg


def test_16149_fusion_de_sous_branche_auteur_re_arme():
    """Controle FN : une fusion dont le second parent n'est PAS un ancetre
    de la base (l'auteur incorpore sa propre sous-branche) introduit du
    contenu d'auteur -- le plancher se re-arme sur elle."""
    def fetch(path):
        if path == "repos/o/r/pulls/42":
            return {"labels": [], "base": {"sha": "ba5e"}}
        if path == "repos/o/r/commits/m3rg3":
            return _commit("m3rg3", "2026-09-07T11:59:00Z", ["auc0", "feat"])
        if path == "repos/o/r/compare/ba5e...feat":
            return {"status": "diverged"}
        raise AssertionError("chemin inattendu: " + path)

    ok, msg = merge_dwell.check("o/r", "m3rg3", 42, 120.0, now=NOW, fetch=fetch)
    assert ok is False
    assert msg.startswith("tete du 2026-09-07T11:59:00Z")


def test_16149_filiation_illisible_reste_stricte():
    """Controle FN : un compare muet ne vaut pas reconnaissance de
    rafraichissement -- la fusion se mesure elle-meme (comportement
    d'avant #16149, plus strict jamais plus lache)."""
    def fetch(path):
        if path == "repos/o/r/pulls/42":
            return {"labels": [], "base": {"sha": "ba5e"}}
        if path == "repos/o/r/commits/m3rg3":
            return _commit("m3rg3", "2026-09-07T11:59:00Z", ["auc0", "0ld"])
        if path.startswith("repos/o/r/compare/"):
            raise merge_dwell.DwellError("compare muet")
        raise AssertionError("chemin inattendu: " + path)

    ok, msg = merge_dwell.check("o/r", "m3rg3", 42, 120.0, now=NOW, fetch=fetch)
    assert ok is False


def test_16149_deux_fusions_empilees_sont_toutes_deux_franchies():
    """Deux update-branch successifs (chacun PROUVE content-free) : la
    remontee franchit les deux et mesure le commit d'auteur d'origine."""
    def fetch(path):
        if path == "repos/o/r/pulls/42":
            return {"labels": [], "base": {"sha": "ba5e"}}
        if path == "repos/o/r/commits/m3rg3":
            return _commit(
                "m3rg3", "2026-09-07T11:59:00Z", ["m3rg2", "ba5e"], tree="7ee0"
            )
        if path == "repos/o/r/commits/m3rg2":
            return _commit(
                "m3rg2", "2026-09-07T10:59:00Z", ["auc0", "0ld"], tree="7ee0"
            )
        if path == "repos/o/r/commits/auc0":
            return _commit("auc0", "2026-09-07T07:00:00Z", ["r00t"])
        if path == "repos/o/r/compare/ba5e...0ld":
            return {"status": "behind", "behind_by": 2}
        raise AssertionError("chemin inattendu: " + path)

    ok, msg = merge_dwell.check(
        "o/r", "m3rg3", 42, 120.0, now=NOW, fetch=fetch,
        run_git=_git_proving("7ee0"),
    )
    assert ok is True
    assert "2026-09-07T07:00:00Z" in msg


def test_16149_payload_pr_sans_base_leve():
    """Un payload PR sans base.sha est un etat illisible : DwellError (rule 1
    -- on refuse, on ne mesure pas sur une supposition)."""
    def fetch(path):
        if path == "repos/o/r/pulls/42":
            return {"labels": []}
        raise AssertionError("chemin inattendu: " + path)

    with pytest.raises(merge_dwell.DwellError):
        merge_dwell.check("o/r", "abc", 42, 120.0, now=NOW, fetch=fetch)


# --- CR ai-01 2026-09-16 : la forme des parents ne prouve pas l'absence de
# contenu d'auteur ; l'exemption exige une equivalence d'arbre PROUVEE ----


def _cr_payloads(tree):
    """Le contre-exemple exact de la review : head merge frais a 11:59,
    parents [author-old, base], auteur ancien a 08:00 -- NOW = 12:00, donc
    mesurer l'auteur rend le plancher ecoule (240 min), mesurer la fusion
    le re-arme (1 min)."""
    def fetch(path):
        if path == "repos/o/r/pulls/42":
            return {"labels": [], "base": {"sha": "ba5e"}}
        if path == "repos/o/r/commits/m3rg3":
            return _commit(
                "m3rg3", "2026-09-07T11:59:00Z", ["auc0", "ba5e"], tree=tree
            )
        if path == "repos/o/r/commits/auc0":
            return _commit("auc0", "2026-09-07T08:00:00Z", ["r00t"])
        raise AssertionError("chemin inattendu: " + path)
    return fetch


def test_cr_20260916_resolution_manuelle_substantive_re_arme():
    """LE faux negatif de la review : merge manuel de la base porteur d'une
    resolution de conflit substantielle -- l'arbre du commit DIFFERE de
    l'auto-merge (res0 != auto). La fusion reste authoritative : le plancher
    se re-arme sur 11:59, l'ok=True d'avant le repair est impossible."""
    ok, msg = merge_dwell.check(
        "o/r", "m3rg3", 42, 120.0, now=NOW,
        fetch=_cr_payloads(tree="res0"), run_git=_git_proving("a010"),
    )
    assert ok is False, (
        "une resolution d'auteur substantive dans un merge de base doit "
        "re-armer le plancher -- c'est le bypass exact de la review"
    )
    assert msg.startswith("tete du 2026-09-07T11:59:00Z")


def test_cr_20260916_auto_merge_conflitant_re_arme():
    """merge-tree rend non nul : l'auto-merge CONFLIT, donc tout merge reel
    de ces parents ne peut exister qu'avec une resolution d'auteur -- meme
    si l'arbre du commit etait par hasard celui d'un des parents, aucune
    equivalence n'est prouvable : la fusion se mesure."""
    ok, msg = merge_dwell.check(
        "o/r", "m3rg3", 42, 120.0, now=NOW,
        fetch=_cr_payloads(tree="a010"), run_git=_git_conflicting(),
    )
    assert ok is False
    assert msg.startswith("tete du 2026-09-07T11:59:00Z")


def test_cr_20260916_preuve_indisponible_fail_closed():
    """git introuvable : la preuve d'equivalence est indisponible, PAS
    acquise. Fail-closed -- la fusion se mesure elle-meme (le trade-off
    assume de la CR : jamais d'exemption sur une absence de preuve)."""
    ok, msg = merge_dwell.check(
        "o/r", "m3rg3", 42, 120.0, now=NOW,
        fetch=_cr_payloads(tree="a010"), run_git=_git_absent(),
    )
    assert ok is False
    assert msg.startswith("tete du 2026-09-07T11:59:00Z")


def test_cr_20260916_payload_sans_tree_fail_closed():
    """Le payload API ne porte pas commit.tree.sha : la comparaison
    d'equivalence est incomplete -- pas d'exemption sur une moitie de
    preuve."""
    ok, msg = merge_dwell.check(
        "o/r", "m3rg3", 42, 120.0, now=NOW,
        fetch=_cr_payloads(tree=None), run_git=_git_proving("a010"),
    )
    assert ok is False
    assert msg.startswith("tete du 2026-09-07T11:59:00Z")


def test_cr_20260916_vrai_update_branch_equivalent_passe_toujours():
    """Controle FP : un update-branch REEL (arbre du commit == auto-merge)
    franchit toujours la remontee -- le repair ne retablit pas la taxe de
    2 h pour le cas legitime #16149."""
    ok, msg = merge_dwell.check(
        "o/r", "m3rg3", 42, 120.0, now=NOW,
        fetch=_cr_payloads(tree="a010"), run_git=_git_proving("a010"),
    )
    assert ok is True
    assert "2026-09-07T08:00:00Z" in msg


def test_le_verdict_ne_dit_jamais_d_attendre():
    """#15726 : le message d'un plancher non ecoule ne doit pas fabriquer de l'attente.

    Ce test asserte des ABSENCES, et c'est voulu : la regression qu'il attrape
    n'est pas un calcul faux, c'est une PHRASE qui revient. Le verdict etait
    juste (`False`) tout en disant « aucun geste manuel n'est requis » -- une
    instruction d'attente, machine-emise sur chaque gate rouge, adossee a un
    balayage annonce horaire dont la cadence mesuree est de 2 h 33 a 5 h 18
    (#15197). Un organe qui dit au worker de ne rien faire est le frein que le
    mandat user du 2026-09-12 demande de retirer.
    """
    _, _, msg = merge_dwell.evaluate(
        datetime(2026, 9, 7, 11, 55, tzinfo=timezone.utc), NOW, 120.0, waived=False
    )
    assert "aucun geste" not in msg
    assert "geste manuel n'est requis" not in msg
    # Le mot « horaire » seul re-annonce la cadence fausse que #15197 mesure.
    assert "balayage horaire" not in msg
    # Et ce qui doit y etre : la lane continue, et peut rejouer elle-meme.
    assert "NE PAS ATTENDRE" in msg
    assert "rerun" in msg


# --- CR ai-01 2026-09-16 19:10Z : la preuve doit etre ATTEIGNABLE dans le
# checkout shallow du gate (integration depot reel, chemin de production
# `_default_run_git`) ------------------------------------------------------


def _git_version_supported():
    """`git merge-tree --write-tree` demande Git >= 2.38 (CR 2026-09-16).

    #17448 : passe par ``_GIT`` (fige au module) -- un ``git`` nu serait
    re-resolu via le PATH *au moment de l'appel*, sensible a toute pollution
    (CreateProcess lit le PATH du process APPELANT, cf #17186/#17172).
    """
    try:
        out = subprocess.run(
            [_GIT, "--version"], capture_output=True, text=True,
            encoding="utf-8", errors="replace"
        ).stdout
    except OSError:
        return False
    parts = out.strip().split()
    if len(parts) < 3 or parts[0] != "git":
        return False
    try:
        major, minor = (int(x) for x in parts[2].split(".")[:2])
    except ValueError:
        return False
    return (major, minor) >= (2, 38)


def test_git_version_supported_immune_to_path_pollution(tmp_path, monkeypatch):
    """#17448, controle negatif : un faux git en tete de PATH ne change pas le
    verdict de ``_git_version_supported`` -- la resolution est figee au module
    (_GIT, chemin absolu), pas refaite par appel.

    Faux sous Windows : CreateProcess ne resout JAMAIS un ``.bat`` pour un nom
    nu, le faux doit etre un ``.exe``. Une copie de ``where.exe`` nommee
    ``git.exe`` repond n'importe quoi a ``--version`` : le parse echoue, le
    verdict tombe a False -- si l'appel passait par le PATH pollue.
    Pre-fix (``git`` nu) : rouge. Post-fix (_GIT fige) : vert.
    """
    expected = _git_version_supported()  # mesure AVANT pollution du PATH
    fake_dir = tmp_path / "fakebin"
    fake_dir.mkdir()
    if os.name == "nt":
        where_exe = Path(os.environ["SystemRoot"]) / "System32" / "where.exe"
        shutil.copy(where_exe, fake_dir / "git.exe")
    else:
        fake = fake_dir / "git"
        fake.write_text('#!/bin/sh\necho "git version 1.9.0"\n', encoding="utf-8")
        fake.chmod(0o755)
    monkeypatch.setenv("PATH", str(fake_dir) + os.pathsep + os.environ["PATH"])
    assert _git_version_supported() == expected


# Resolution git FIGEE au module (#17172/#17448) : resoudre "git" via le PATH a
# chaque appel rend la suite sensible a toute pollution ulterieure de
# os.environ["PATH"] par un test anterieur -- le discriminateur observe
# (git qui interprete file:///C:/ en /C:/, POSIX) disparait des qu'on
# fige le binaire. Le module est importe (collected) avant toute
# execution de test : la resolution est faite sur un PATH propre.
_GIT = shutil.which("git") or "git"


def _git(cwd, *args, env=None):
    e = {
        "GIT_AUTHOR_NAME": "test", "GIT_AUTHOR_EMAIL": "test@local",
        "GIT_COMMITTER_NAME": "test", "GIT_COMMITTER_EMAIL": "test@local",
    }
    if env:
        e.update(env)
    return subprocess.run(
        [_GIT, *args], cwd=str(cwd), env={**os.environ, **e},
        capture_output=True, text=True, encoding="utf-8", errors="replace",
    )


def _git_ok(result, what):
    assert result.returncode == 0, "{} a echoue:\n{}\n{}".format(
        what, result.stdout, result.stderr
    )


def _build_gate_topology(tmp_path, substantive=False):
    """Mini-depot REEL simulant la topologie du gate (`pr-gate.yml` :
    `actions/checkout@v4` sans fetch-depth -> checkout shallow depth 1). Le
    clone gate ne porte que la tete de PR ; les parents du merge de base en
    sont absents. Renvoie (chemin du clone, info) avec les sha/arbres REELS.

    `substantive=False` : update-branch legitime (arbre == auto-merge).
    `substantive=True`  : merge --no-commit + contenu d'auteur ajoute (arbre
    != auto-merge) -- la resolution manuelle substantive de la CR."""
    origin = tmp_path / "origin"
    uri = origin.as_uri()
    _git_ok(_git(tmp_path, "init", "--bare", "-b", "main", str(origin)),
            "init origin")
    work = tmp_path / "work"
    _git_ok(_git(tmp_path, "clone", uri, str(work)), "clone work")
    _git(work, "config", "user.name", "test")
    _git(work, "config", "user.email", "test@local")
    _git_ok(_git(work, "commit", "--allow-empty", "-m", "b0"), "b0")
    root_sha = _git(work, "rev-parse", "HEAD").stdout.strip()
    for i in range(40):
        (work / "g{:02d}".format(i)).write_text("g", encoding="utf-8")
        _git(work, "add", "-A")
        _git_ok(_git(work, "commit", "-m", "base{}".format(i)),
                "base{}".format(i))
    base_tip = _git(work, "rev-parse", "main").stdout.strip()

    author_env = {"GIT_AUTHOR_DATE": "2026-09-07T08:00:00Z",
                  "GIT_COMMITTER_DATE": "2026-09-07T08:00:00Z"}
    _git_ok(_git(work, "checkout", "-b", "pr", root_sha), "branch pr")
    (work / "a").write_text("a1", encoding="utf-8")
    _git(work, "add", "-A")
    _git_ok(_git(work, "commit", "-m", "a1", env=author_env), "a1")
    (work / "b").write_text("b1", encoding="utf-8")
    _git(work, "add", "-A")
    _git_ok(_git(work, "commit", "-m", "a2", env=author_env), "a2")
    author_tip = _git(work, "rev-parse", "HEAD").stdout.strip()

    merge_env = {"GIT_AUTHOR_DATE": "2026-09-07T11:59:00Z",
                 "GIT_COMMITTER_DATE": "2026-09-07T11:59:00Z"}
    if substantive:
        _git_ok(_git(work, "merge", "--no-commit", "main"), "merge no-commit")
        with (work / "a").open("a", encoding="utf-8") as fh:
            fh.write("\nresolution substantive d'auteur")
        _git(work, "add", "-A")
        _git_ok(_git(work, "commit", "-m", "merge resolution", env=merge_env),
                "commit resolution")
    else:
        _git_ok(_git(work, "merge", "-m", "update-branch merge", "main",
                     env=merge_env), "merge update-branch")
    merge_sha = _git(work, "rev-parse", "HEAD").stdout.strip()
    merge_tree = _git(work, "rev-parse", merge_sha + "^{tree}").stdout.strip()

    _git_ok(_git(work, "push", "origin", "main"), "push main")
    _git_ok(_git(work, "push", "origin", "pr"), "push pr")

    gate = tmp_path / "gate"
    _git_ok(_git(tmp_path, "clone", "--depth=1", "--branch", "pr",
                 uri, str(gate)), "clone gate shallow")
    return gate, {
        "merge_sha": merge_sha, "merge_tree": merge_tree,
        "merge_date": "2026-09-07T11:59:00Z", "author_tip": author_tip,
        "author_date": "2026-09-07T08:00:00Z", "base_tip": base_tip,
        "root_sha": root_sha,
    }


def _shallow_fetch_payloads(info):
    """Payloads API coherents avec le depot REEL construit : les sha et
    arbres cites sont ceux du repo ; seules les lectures gh api sont fakes."""
    def fetch(path):
        if path == "repos/o/r/pulls/42":
            return {"labels": [], "base": {"sha": info["base_tip"]}}
        if path == "repos/o/r/commits/" + info["merge_sha"]:
            return _commit(info["merge_sha"], info["merge_date"],
                           [info["author_tip"], info["base_tip"]],
                           tree=info["merge_tree"])
        if path == "repos/o/r/commits/" + info["author_tip"]:
            return _commit(info["author_tip"], info["author_date"],
                           [info["root_sha"]])
        raise AssertionError("chemin inattendu: " + path)
    return fetch


@pytest.mark.skipif(not _git_version_supported(),
                    reason="git >= 2.38 requis (merge-tree --write-tree)")
def test_cr_20260916_update_branch_legitime_franchit_le_checkout_shallow(
    tmp_path, monkeypatch
):
    """LE defaut de la CR 19:10Z : dans le checkout shallow du gate
    (actions/checkout depth 1), les parents ramenes en --depth=1 n'ont aucun
    historique commun -> merge-base indisponible, merge-tree refusait de
    calculer -> la preuve d'equivalence etait inatteignable et meme le
    update-branch LEGITIME se re-armait 120 min. Avec l'approfondissement
    borne, l'exemption est prouvable et la remontee mesure le commit
    d'auteur (T-240 min) -- plancher ecoule."""
    gate, info = _build_gate_topology(tmp_path, substantive=False)
    monkeypatch.chdir(gate)
    ok, msg = merge_dwell.check(
        "o/r", info["merge_sha"], 42, 120.0, now=NOW,
        fetch=_shallow_fetch_payloads(info),
        run_git=merge_dwell._default_run_git,
    )
    assert ok is True, msg
    assert info["author_date"] in msg, (
        "le plancher doit se mesurer sur le commit d'auteur, pas la fusion"
    )


@pytest.mark.skipif(not _git_version_supported(),
                    reason="git >= 2.38 requis (merge-tree --write-tree)")
def test_cr_20260916_resolution_substantive_re_arme_le_checkout_shallow(
    tmp_path, monkeypatch
):
    """Dans la MEME topologie shallow, un merge de base porteur de contenu
    d'auteur (arbre != auto-merge) reste autoritatif : le plancher se re-arme
    sur la fusion (T-1 min)."""
    gate, info = _build_gate_topology(tmp_path, substantive=True)
    monkeypatch.chdir(gate)
    ok, msg = merge_dwell.check(
        "o/r", info["merge_sha"], 42, 120.0, now=NOW,
        fetch=_shallow_fetch_payloads(info),
        run_git=merge_dwell._default_run_git,
    )
    assert ok is False, msg
    assert msg.startswith("tete du " + info["merge_date"])


def test_cr_20260916_approfondissement_indisponible_fail_closed():
    """Le deepen ne repond plus (reseau) : la preuve reste indisponible, la
    fusion se mesure elle-meme -- l'approfondissement ne transforme jamais
    un echec en exemption."""
    def run_git(args):
        if args[:2] == ["cat-file", "-e"]:
            return 0, ""
        if args[0] == "merge-base":
            return 1, ""
        if args[:2] == ["rev-parse", "--is-shallow-repository"]:
            return 0, "true\n"
        if args[0] == "fetch":  # deepen : plus rien ne repond
            return 128, ""
        if args[:2] == ["merge-tree", "--write-tree"]:
            return 128, "fatal: refusing to merge unrelated histories"
        raise AssertionError("git inattendu: " + " ".join(args))

    ok, msg = merge_dwell.check(
        "o/r", "m3rg3", 42, 120.0, now=NOW,
        fetch=_cr_payloads(tree="a010"), run_git=run_git,
    )
    assert ok is False
    assert msg.startswith("tete du 2026-09-07T11:59:00Z")


def test_cr_20260916_repo_complet_sans_merge_base_reste_fail_closed():
    """Depot COMPLET (non shallow) sans merge-base = historiques veritablement
    sans relation : --deepen y est refuse par git et on ne tente AUCUN fetch
    -- la fusion se mesure elle-meme."""
    calls = []

    def run_git(args):
        calls.append(args[0])
        if args[:2] == ["cat-file", "-e"]:
            return 0, ""
        if args[0] == "merge-base":
            return 1, ""
        if args[:2] == ["rev-parse", "--is-shallow-repository"]:
            return 0, "false\n"
        if args[:2] == ["merge-tree", "--write-tree"]:
            return 128, "fatal: refusing to merge unrelated histories"
        raise AssertionError("git inattendu: " + " ".join(args))

    ok, msg = merge_dwell.check(
        "o/r", "m3rg3", 42, 120.0, now=NOW,
        fetch=_cr_payloads(tree="a010"), run_git=run_git,
    )
    assert ok is False
    assert "fetch" not in calls, "un depot complet sans merge-base ne fetch pas"


def test_git_helper_immune_to_path_pollution(tmp_path, monkeypatch):
    """#17172 -- non-regression : le helper _git doit utiliser le binaire
    resolu a l'import (_GIT, chemin absolu), pas re-resoudre ``git`` dans le
    PATH courant. Un test anterieur qui pollue ``os.environ["PATH"]`` avec un
    bin/ factice en tete ne doit pas detourner les topologies reelles (le
    discriminateur observe : un git qui interprete ``file:///C:/`` en
    ``/C:/``).

    Windows (reserve B.0, mesure sur poste natif) : CreateProcess n'appende
    que ``.exe`` pour un nom nu -- un ``git.bat`` factice est INVISIBLE pour
    ``subprocess(["git", ...])`` et le test restait vert pre-fix. Le faux
    mesurable est une copie de ``where.exe`` nommee ``git.exe`` : vrai ``.exe``
    en tete du PATH, il EST choisi par l'appel nu (la recherche CreateProcess
    lit le PATH du processus APPELANT, que monkeypatch.setenv mute -- pas
    celui de ``env=`` passe a l'enfant) et echoue (rc!=0, stdout vide).
    Pre-fix : rouge. Post-fix : _GIT fige a l'import sous PATH propre, le
    vrai git repond."""
    marker = tmp_path / "fake_git_called"
    bindir = tmp_path / "bin"
    bindir.mkdir()
    if os.name == "nt":
        fake = bindir / "git.exe"
        shutil.copy(
            Path(os.environ.get("SystemRoot", r"C:\Windows")) / "System32" / "where.exe",
            fake,
        )
    else:
        fake = bindir / "git"
        fake.write_text("#!/bin/sh\ntouch '" + str(marker) + "'\nexit 1\n", encoding="utf-8")
        fake.chmod(fake.stat().st_mode | 0o111)
    monkeypatch.setenv("PATH", str(bindir) + os.pathsep + os.environ.get("PATH", ""))
    r = _git(tmp_path, "--version")
    assert r.returncode == 0, r.stderr
    # Windows : le faux (where.exe copie) repond rc!=0 avec stdout vide --
    # la signature du VRAI git fait foi. POSIX : le faux ecrit un marqueur.
    assert "git version" in r.stdout, "stdout != vrai git : {!r}".format(r.stdout[:80])
    assert not marker.exists(), "le git factice du PATH pollue a ete appele"
    assert Path(_GIT).name.lower().startswith("git"), _GIT


# --- 7. Q67 -- le meme SHA de contenu sert a merge_ready -----------------------

def _refresh_fetch(tree):
    def fetch(path):
        if path == "repos/o/r/commits/m3rg3":
            return _commit(
                "m3rg3", "2026-09-07T11:59:00Z", ["auc0", "ba5e"], tree=tree
            )
        if path == "repos/o/r/commits/auc0":
            return _commit("auc0", "2026-09-07T09:00:00Z", ["r00t"])
        raise AssertionError("chemin inattendu: " + path)
    return fetch


def test_q67_sha_de_contenu_franchit_un_rafraichissement_prouve():
    sha = merge_dwell.last_authoritative_sha(
        "o/r", "m3rg3", "ba5e", fetch=_refresh_fetch("7ee0"),
        run_git=_git_proving("7ee0"),
    )
    assert sha == "auc0"


def test_q67_sha_de_contenu_s_arrete_sur_une_resolution_d_auteur():
    sha = merge_dwell.last_authoritative_sha(
        "o/r", "m3rg3", "ba5e", fetch=_refresh_fetch("d1ff"),
        run_git=_git_proving("7ee0"),
    )
    assert sha == "m3rg3"


def test_q67_date_et_sha_suivent_la_meme_remontee():
    fetch = _refresh_fetch("7ee0")
    when = merge_dwell.last_authoritative_committed_at(
        "o/r", "m3rg3", "ba5e", fetch=fetch, run_git=_git_proving("7ee0"),
    )
    assert when.isoformat().startswith("2026-09-07T09:00:00")


# --- 7 bis. commit vide du cote PR (#26899, 2026-11-16) ------------------------

def _empty_fetch(files=(), parent_tree="7ee0", compare="ahead", head="v1de"):
    """Tete `v1de` = commit vide (files=[]) au-dessus de `c0de`, dernier commit
    de contenu (09:00). `files=None` retire la cle ; `compare=None` rend la
    comparaison illisible."""
    def fetch(path):
        if path == "repos/o/r/commits/m3rg3":
            return _commit("m3rg3", "2026-11-16T15:17:00Z", ["v1de", "ba5e"],
                           tree="7ee0")
        if path == "repos/o/r/commits/v1de":
            payload = _commit("v1de", "2026-11-16T15:13:00Z", ["c0de"],
                              tree="7ee0")
            if files is not None:
                payload["files"] = list(files)
            return payload
        if path == "repos/o/r/commits/c0de":
            return _commit("c0de", "2026-11-16T09:00:00Z", ["r00t"],
                           tree=parent_tree)
        if path == "repos/o/r/compare/ba5e...c0de":
            if compare is None:
                raise merge_dwell.DwellError("compare muet")
            return {"status": compare}
        raise AssertionError("chemin inattendu: " + path)
    return fetch, head


def _walk(fetch_head):
    fetch, head = fetch_head
    return merge_dwell.last_authoritative_sha(
        "o/r", head, "ba5e", fetch=fetch, run_git=_git_proving("7ee0"))


def test_26899_commit_vide_ne_rearme_pas_le_plancher():
    fetch, head = _empty_fetch()
    assert _walk((fetch, head)) == "c0de"
    when = merge_dwell.last_authoritative_committed_at(
        "o/r", head, "ba5e", fetch=fetch, run_git=_git_proving("7ee0"))
    assert when.isoformat().startswith("2026-11-16T09:00:00")


def test_26899_rafraichissement_puis_commit_vide_comme_sur_la_pr():
    # la forme exacte de #26899 : fusion de main au-dessus du commit vide
    assert _walk(_empty_fetch(head="m3rg3")) == "c0de"


@pytest.mark.parametrize("kwargs", [
    {"files": [{"filename": "a.py"}]},  # commit de contenu
    {"files": None},                     # preuve absente
    {"parent_tree": "d1ff"},             # arbre du parent different
    {"compare": "behind"},               # parent sur la base : pas cote PR
    {"compare": "identical"},
    {"compare": None},                   # comparaison illisible
])
def test_26899_sans_les_trois_preuves_le_commit_se_mesure(kwargs):
    assert _walk(_empty_fetch(**kwargs)) == "v1de"


# --- 8. #18686 -- le label merge-dwell-waived ne joue que si main est rouge --

def _pr_with_label_fetch(workflow_runs=None, red_read_fails=False,
                          workflow_runs_by_yml=None, main_check_runs=None,
                          head_check_runs=None, earlier_commits=None,
                          earlier_check_runs=None, main_history=None,
                          history_check_runs=None):
    """Fetch fake pour une PR JEUNE (tete a 11:55, NOW=12:00) portant le label.

    `workflow_runs` : liste de dict workflow-runs sur `main` pour le workflow
    canonique `Scripts & Notebook-Tools Tests` (yml `scripts-tests.yml`).
    Raccourci : si `workflow_runs_by_yml` est fourni, il surcharge par yml.

    `red_read_fails` : la lecture de la couleur de main leve DwellError
    (API muette) pour le workflow canonique.

    `main_check_runs` / `head_check_runs` (#22085) : check-runs de la tete de
    `main` et de la tete de la PR. Defaut vide = aucune preuve de reparation,
    donc la seconde voie reste fermee : les tests de #18686/#18790 gardent
    exactement le verdict qu'ils mesuraient.

    `earlier_commits` / `earlier_check_runs` (review 5622234166) : commits
    anterieurs de la PR et leurs check-runs par sha -- la mesure reelle des
    organes PR-only, qui n'ont AUCUN check-run sur main. Defaut vide.

    `main_history` / `history_check_runs` (#32470) : l'historique de la
    branche par defaut (les SHA, du plus recent au plus ancien) et les
    check-runs de ces commits -- la lecture au GRAIN DU CHECK-RUN, celle de
    la sentinelle `main-red`. Defaut vide = aucun commit juge, donc cette
    lecture ne prouve rien.
    """
    by_yml = dict(workflow_runs_by_yml or {})
    if workflow_runs is not None and "scripts-tests.yml" not in by_yml:
        by_yml["scripts-tests.yml"] = workflow_runs

    def fetch(path):
        if path == "repos/o/r/pulls/42":
            return {
                "labels": [{"name": merge_dwell.WAIVER_LABEL}],
                "base": {"sha": "ba5e0000"},
            }
        if path == "repos/o/r/commits/abc":
            return {"commit": {"committer": {"date": "2026-09-07T11:55:00Z"}}}
        if path == "repos/o/r/commits/main/check-runs?per_page=100":
            return {"check_runs": list(main_check_runs or [])}
        if path == "repos/o/r/commits/abc/check-runs?per_page=100":
            return {"check_runs": list(head_check_runs or [])}
        # #32470 : l'historique de la branche par defaut et les check-runs
        # de ses commits (le grain de la sentinelle `main-red`).
        if path == "repos/o/r/commits?sha=main&per_page=20":
            return [{"sha": s} for s in (main_history or [])]
        for sha, runs in (history_check_runs or {}).items():
            if path == "repos/o/r/commits/{}/check-runs?per_page=100".format(sha):
                return {"check_runs": list(runs)}
        if path == "repos/o/r/pulls/42/commits?per_page=10":
            return [{"sha": s} for s in (earlier_commits or [])]
        for sha, runs in (earlier_check_runs or {}).items():
            if path == "repos/o/r/commits/{}/check-runs?per_page=100".format(sha):
                return {"check_runs": list(runs)}
        if path == "repos/o/r":
            if red_read_fails:
                raise merge_dwell.DwellError("repos muet")
            return {"default_branch": "main"}
        # API workflow-directe : un seul yml par appel.
        for yml, runs in by_yml.items():
            expected = (
                "repos/o/r/actions/workflows/{}/runs"
                "?branch=main&event=push&status=completed&per_page=10"
            ).format(yml)
            if path == expected:
                if red_read_fails:
                    raise merge_dwell.DwellError("actions/workflows muets")
                return {"workflow_runs": runs or []}
        raise AssertionError("chemin inattendu: " + path)
    return fetch


def test_18686_label_main_vert_le_plancher_est_garde():
    """Critere de fermeture 1 : label pose alors que `main` est vert -- le gate
    garde le plancher. C'est le geste du 01/10 (#18502, #18676) : une lane
    posait le label sur du contenu sans aucun rapport avec un rouge."""
    ok, msg = merge_dwell.check(
        "o/r", "abc", 42, 120.0, now=NOW,
        fetch=_pr_with_label_fetch(workflow_runs=[
            {"name": "Scripts & Notebook-Tools Tests", "conclusion": "success",
             "created_at": "2026-09-07T10:00:00Z"},
            {"name": "Re-aggregate stale PR gate verdicts", "conclusion": "success",
             "created_at": "2026-09-07T11:00:00Z"},
        ]),
    )
    assert ok is False, "main vert : le label ne doit PAS lever le plancher"
    assert "condition non remplie" in msg
    assert msg.startswith("tete du 2026-09-07T11:55:00Z"), (
        "le plancher doit se mesurer normalement, comme si le label etait absent"
    )


def test_18686_label_main_rouge_le_plancher_est_leve_avec_motif():
    """Critere de fermeture 2 : label pose alors que `main` a Scripts Tests
    en failure -- le gate leve le plancher ET le motif releve vit dans le
    message. C'est le seul cas qui ouvre la derogation en pratique (le check
    `PR gate` ne tourne pas sur main, c'est l'objection de myia-ai-01 sur
    #18796)."""
    ok, msg = merge_dwell.check(
        "o/r", "abc", 42, 120.0, now=NOW,
        fetch=_pr_with_label_fetch(workflow_runs=[
            {"name": "Scripts & Notebook-Tools Tests", "conclusion": "failure",
             "created_at": "2026-09-07T10:30:00Z",
             "html_url": "https://github.com/o/r/actions/runs/12345"},
            {"name": "Re-aggregate stale PR gate verdicts", "conclusion": "success",
             "created_at": "2026-09-07T11:00:00Z"},
        ]),
    )
    assert ok is True, "main Scripts Tests rouge : la derogation doit jouer"
    assert "dwell leve par le label" in msg
    assert "main rouge: workflow `Scripts & Notebook-Tools Tests` en echec" in msg, (
        "le motif doit rester lisible dans le log du gate"
    )


def test_18790_rouge_non_PR_gate_ne_leve_pas_la_derogation():
    """#18790 : un workflow non-listé rouge sur main ne leve PAS la
    derogation. Le critère est explicite (MAIN_RED_WORKFLOWS) : un rouge
    CodeQL ou Gitleaks sur main ne bloque aucun merge -- il ne justifie
    donc pas un bypass DWELL."""
    ok, msg = merge_dwell.check(
        "o/r", "abc", 42, 120.0, now=NOW,
        fetch=_pr_with_label_fetch(workflow_runs=[
            {"name": "CodeQL", "conclusion": "failure",
             "created_at": "2026-09-07T09:00:00Z"},
            {"name": "Scripts & Notebook-Tools Tests", "conclusion": "success",
             "created_at": "2026-09-07T10:00:00Z"},
        ]),
    )
    assert ok is False, (
        "main avec rouge non-listé uniquement : le label ne doit PAS "
        "lever le plancher (Scripts Tests est vert)"
    )
    assert "condition non remplie" in msg


def test_18790_latest_wins_parmi_runs_PR_gate_multiples():
    """#18790 : parmi plusieurs runs `Scripts & Notebook-Tools Tests` sur main,
    le pli latest-wins par `created_at` selectionne le bon verdict. Cas : un
    run Scripts Tests rouge recent est pris en compte ; un vert anterieur
    est ignore.

    Note : avec l'API workflow-directe (per_page=10) le serveur rend lui-meme
    les runs les plus recents du workflow -- le pli latest-wins reste une
    defense-en-profondeur contre une eventuelle divergence de tri. Depuis
    #19069, les runs `cancelled`/`skipped` sont sautes cote client."""
    ok, msg = merge_dwell.check(
        "o/r", "abc", 42, 120.0, now=NOW,
        fetch=_pr_with_label_fetch(workflow_runs=[
            {"name": "Scripts & Notebook-Tools Tests", "conclusion": "failure",
             "created_at": "2026-09-07T11:55:00Z",
             "html_url": "https://github.com/o/r/actions/runs/2"},
        ]),
    )
    assert ok is True, "le run le plus recent (failure Scripts Tests) leve la derogation"
    assert "dwell leve par le label" in msg


def test_18686_couleur_de_main_illisible_ne_leve_pas():
    """Fail-closed : une couleur de main illisible ne vaut PAS rouge -- la
    derogation ne franchise jamais sur une absence de preuve. Le plancher
    s'applique normalement, le gate ne refuse pas (ce n'est pas une erreur
    d'etat de PR, c'est une derogation non prouvee)."""
    ok, msg = merge_dwell.check(
        "o/r", "abc", 42, 120.0, now=NOW,
        fetch=_pr_with_label_fetch(red_read_fails=True),
    )
    assert ok is False
    assert "condition non remplie" in msg


def test_18796_workflow_en_cours_ne_compte_pas_comme_rouge():
    """Un workflow-run NON complete (status in_progress / conclusion null)
    n'est ni vert ni rouge : seul un `completed`/`failure` prouve le rouge.
    Meme esprit que l'ancien test_18686_check_run_en_cours_ne_compte_pas_comme_rouge,
    transpose au nouveau schema workflow_runs / MAIN_RED_WORKFLOWS."""
    ok, _ = merge_dwell.check(
        "o/r", "abc", 42, 120.0, now=NOW,
        fetch=_pr_with_label_fetch(workflow_runs=[
            {"name": "Scripts & Notebook-Tools Tests", "status": "in_progress",
             "conclusion": None, "created_at": "2026-09-07T11:55:00Z"},
        ]),
    )
    assert ok is False


def test_18686_sans_label_la_couleur_de_main_n_est_pas_lue():
    """Economie ET neutralite : une PR non labellisee ne declenche AUCUNE
    lecture de la couleur de main -- le guard n'ajoute de latence qu'au cas
    qu'il sert a juger."""
    def fetch(path):
        if path == "repos/o/r/pulls/42":
            return {"labels": [], "base": {"sha": "ba5e0000"}}
        if path == "repos/o/r/commits/abc":
            return {"commit": {"committer": {"date": "2026-09-07T11:55:00Z"}}}
        raise AssertionError(
            "lecture inattendue hors derogation labellisee: " + path
        )

    ok, msg = merge_dwell.check("o/r", "abc", 42, 120.0, now=NOW, fetch=fetch)
    assert ok is False
    assert "condition non remplie" not in msg


def test_18686_label_invalide_ne_casse_pas_le_message_relisible():
    """Le note « condition non remplie » est APPENQUE apres le message de
    plancher : la forme relisible par le picker (#15910) doit tenir."""
    ok, _, msg = merge_dwell.evaluate(
        NOW - timedelta(minutes=7), NOW, 120.0, waived=False
    )
    parsed = merge_dwell.parse_pending_message(msg + " -- label `x` present")
    assert parsed is not None and parsed["remaining_min"] == 113


def test_18686_evaluate_rend_le_motif_de_derogation():
    """Le motif vit dans le message de derogation -- une derogation sans
    motif publie serait une ligne de label que rien ne justifie."""
    ok, _, msg = merge_dwell.evaluate(
        NOW - timedelta(minutes=1), NOW, 120.0, waived=True,
        waiver_motif="main rouge: check `PR gate` en echec sur main",
    )
    assert ok is True
    assert "main rouge: check `PR gate` en echec sur main" in msg


# --- 9. #18796 (round 2) -- l'API workflow-directe reste correcte quand le
# run est plus ancien que la fenetre de 100 runs d'autres workflows ---

def test_18796_workflow_direct_indépendant_de_la_fenetre_globale():
    """#18796 round 2 (CR ai-01 18:55Z) : un main reellement rouge sur
    `scripts-tests.yml` DOIT lever la derogation meme si le dernier run de
    ce workflow est plus ancien que 100 runs d'autres workflows sur main
    (cas reel mesure le 2026-10-02 18:33Z : 100 runs sur main couvraient
    35 minutes ; apres 35-40 min sans merge sous `scripts/**`, le run
    `scripts-tests.yml` sort de la fenetre globale, et l'approche
    `actions/runs?branch=main&per_page=100` rendait `None`).

    L'API workflow-directe `actions/workflows/scripts-tests.yml/runs
    ?per_page=10` n'a pas cette borne -- elle rend les DERNIERS runs du
    workflow, quelle que soit leur anciennete. Le test exerce cette voie
    en passant un run `failure` vieux de 2h, et verifie que la
    derogation leve bien, et que le motif releve reste lisible."""
    import datetime as _dt
    now = _dt.datetime(2026, 10, 2, 18, 0, 0, tzinfo=_dt.timezone.utc)
    two_hours_ago = (now - _dt.timedelta(hours=2)).strftime("%Y-%m-%dT%H:%M:%SZ")
    ok, msg = merge_dwell.check(
        "o/r", "abc", 42, 120.0, now=now,
        fetch=_pr_with_label_fetch(workflow_runs_by_yml={
            "scripts-tests.yml": [
                {"name": "Scripts & Notebook-Tools Tests",
                 "conclusion": "failure",
                 "created_at": two_hours_ago,
                 "html_url": "https://github.com/o/r/actions/runs/12345"},
            ],
        }),
    )
    assert ok is True, (
        "un run Scripts Tests failure vieux de 2h DOIT lever la derogation "
        "via l'API workflow-directe, sans dependre de la fenetre globale"
    )
    assert "dwell leve par le label" in msg
    assert "main rouge: workflow `Scripts & Notebook-Tools Tests`" in msg
    assert "12345" in msg, "l'id du run doit etre dans le motif (lecture a la relecture)"


def test_18796_workflow_direct_run_success_ne_leve_pas():
    """Garde-fou : un run `success` (meme vieux de 2h) sur le workflow
    canonique ne leve PAS la derogation -- la fenetre de 100 ne sert
    plus, mais le verdict `success` reste vert par nature.

    La tete de PR est fixee a 7 minutes avant NOW (avant le plancher
    120 min), pour que la seule issue soit bien le verdict 'success'
    de main et non un plancher deja expire."""
    import datetime as _dt
    now = _dt.datetime(2026, 10, 2, 18, 0, 0, tzinfo=_dt.timezone.utc)
    two_hours_ago = (now - _dt.timedelta(hours=2)).strftime("%Y-%m-%dT%H:%M:%SZ")
    head_at = (now - _dt.timedelta(minutes=7)).strftime("%Y-%m-%dT%H:%M:%SZ")

    def fetch(path):
        if path == "repos/o/r/pulls/42":
            return {
                "labels": [{"name": merge_dwell.WAIVER_LABEL}],
                "base": {"sha": "ba5e0000"},
            }
        if path == "repos/o/r/commits/abc":
            return {"commit": {"committer": {"date": head_at}}}
        if path == "repos/o/r":
            return {"default_branch": "main"}
        if path == "repos/o/r/commits/main/check-runs?per_page=100":
            return {"check_runs": []}
        if path == "repos/o/r/commits/abc/check-runs?per_page=100":
            return {"check_runs": []}
        if path == "repos/o/r/pulls/42/commits?per_page=10":
            return []
        if path == (
            "repos/o/r/actions/workflows/scripts-tests.yml/runs"
            "?branch=main&event=push&status=completed&per_page=10"
        ):
            return {"workflow_runs": [
                {"name": "Scripts & Notebook-Tools Tests",
                 "conclusion": "success",
                 "created_at": two_hours_ago,
                 "html_url": "https://github.com/o/r/actions/runs/99999"},
            ]}
        raise AssertionError("chemin inattendu: " + path)

    ok, msg = merge_dwell.check("o/r", "abc", 42, 120.0, now=now, fetch=fetch)
    assert ok is False, "main Scripts Tests vert : le label ne leve pas la derogation"
    assert "condition non remplie" in msg


def test_18796_workflow_direct_aucun_run_ne_leve_pas():
    """Garde-fou : si le workflow n'a aucun run sur main (par exemple
    workflow tout neuf jamais declenche), la derogation ne leve pas --
    le label ne joue qu'avec une couleur de main VERIFIEE rouge."""
    ok, msg = merge_dwell.check(
        "o/r", "abc", 42, 120.0, now=NOW,
        fetch=_pr_with_label_fetch(workflow_runs_by_yml={
            "scripts-tests.yml": [],
        }),
    )
    assert ok is False
    assert "condition non remplie" in msg


# --- 9. #22085 -- la PR qui REPARE un rouge de main derive son plancher ----
#
# Le cas fondateur est #22018 : `Live-read freshness` rouge (organe qui ne
# tourne que sur pull_request) bloquait toutes les PRs de carnet, et la PR qui
# le reparait a quand meme du attendre 120 min -- `MAIN_RED_WORKFLOWS` ne le
# couvrait pas.
#
# Review 5622234166 : un organe PR-only n'a AUCUN check-run a la tete de main
# (12 push-organs mesures, aucun Live-read freshness). Les fixtures de main ne
# portent donc QUE des organes push ; le rouge d'un organe PR-only se mesure
# aux commits ANTERIEURS de la PR qui l'a repare.
#
# La seconde voie n'ouvre PAS la derogation au label seul : elle exige la
# preuve, a la tete de la PR et POSTERIEURE au rouge.

_MAIN_RED_PUSH = {
    "id": 90001,
    "name": "Build Quarto site",
    "conclusion": "failure",
    "started_at": "2026-10-22T08:20:00Z",
}
_HEAD_GREEN_PUSH = {
    "id": 90002,
    "name": "Build Quarto site",
    "conclusion": "success",
    "started_at": "2026-10-22T11:00:00Z",
}
_MAIN_RED_LIVE_READ = {
    "id": 90051,
    "name": "Live-read freshness",
    "conclusion": "failure",
    "started_at": "2026-10-22T08:20:00Z",
}
_HEAD_GREEN_LIVE_READ = {
    "id": 90052,
    "name": "Live-read freshness",
    "conclusion": "success",
    "started_at": "2026-10-22T11:00:00Z",
}


def test_22085_cas_22018_la_pr_qui_repare_le_rouge_est_derogee():
    """Cas #22018 rejoue en forme REELLE (review 5622234166, point 1) : la
    tete de main ne porte QUE des organes push, tous verts -- le rouge de
    `Live-read freshness` (organe PR-only) se voit au commit ANTERIEUR de la
    PR ; la tete le rend vert, posterieurement -> derogation acceptee."""
    ok, msg = merge_dwell.check(
        "o/r", "abc", 42, 120.0, now=NOW,
        fetch=_pr_with_label_fetch(
            workflow_runs_by_yml={"scripts-tests.yml": []},
            main_check_runs=[dict(_HEAD_GREEN_PUSH, id=90061)],
            head_check_runs=[_HEAD_GREEN_LIVE_READ],
            earlier_commits=["0ld5ha0"],
            earlier_check_runs={"0ld5ha0": [_MAIN_RED_LIVE_READ]},
        ),
    )
    assert ok is True, "la PR repare le rouge : le plancher doit lever"
    assert "dwell leve par le label" in msg
    assert "Live-read freshness" in msg, (
        "le motif doit nommer l'organe repare, pas une couleur globale"
    )
    assert "commit anterieur de la PR" in msg, (
        "la provenance du rouge doit etre nommee : organe PR-only, mesure "
        "au passe de la PR -- pas une couleur de main inexistante"
    )


def test_22085_organe_push_rouge_sur_main_repare_a_la_tete():
    """Segment push : un organe qui tourne sur `push` est bien rouge a la
    tete de main (il y existe), la PR le rend vert posterieurement."""
    ok, msg = merge_dwell.check(
        "o/r", "abc", 42, 120.0, now=NOW,
        fetch=_pr_with_label_fetch(
            workflow_runs_by_yml={"scripts-tests.yml": []},
            main_check_runs=[_MAIN_RED_PUSH],
            head_check_runs=[_HEAD_GREEN_PUSH],
        ),
    )
    assert ok is True
    assert "Build Quarto site" in msg
    assert "tete de main" in msg


def test_22085_vert_anterieur_au_rouge_ne_prouve_rien():
    """Review 5622234166, point 2 : une PR dont la jambe a tourne AVANT le
    rouge porte un success anterieur -- ce n'est pas une reparation."""
    ok, msg = merge_dwell.check(
        "o/r", "abc", 42, 120.0, now=NOW,
        fetch=_pr_with_label_fetch(
            workflow_runs_by_yml={"scripts-tests.yml": []},
            main_check_runs=[dict(_MAIN_RED_PUSH,
                                  started_at="2026-10-22T11:30:00Z")],
            head_check_runs=[dict(_HEAD_GREEN_PUSH,
                                  started_at="2026-10-22T11:00:00Z")],
        ),
    )
    assert ok is False, (
        "le vert de la tete (11:00) est ANTERIEUR au rouge de main (11:30) : "
        "la derogation ne doit pas s'ouvrir"
    )
    assert "condition non remplie" in msg


def test_22085_rouge_pr_only_sans_vert_a_la_tete_refuse():
    """Organe PR-only rouge au passe de la PR, mais la tete ne le rend pas
    vert (encore rouge) -> plancher garde."""
    ok, msg = merge_dwell.check(
        "o/r", "abc", 42, 120.0, now=NOW,
        fetch=_pr_with_label_fetch(
            workflow_runs_by_yml={"scripts-tests.yml": []},
            main_check_runs=[],
            head_check_runs=[dict(_MAIN_RED_LIVE_READ, id=90053,
                                  started_at="2026-10-22T11:00:00Z")],
            earlier_commits=["0ld5ha0"],
            earlier_check_runs={"0ld5ha0": [_MAIN_RED_LIVE_READ]},
        ),
    )
    assert ok is False
    assert "condition non remplie" in msg


def test_22085_pagination_le_nom_preuve_en_page_2_est_lu():
    """Review 5622234166, point 3 : la tete d'une PR de carnets porte 129
    check-runs ; sans pagination, le nom-preuve en page 2 fermait la voie
    a tort, precisement sur la population visee."""
    filler = [
        {"id": 91000 + i, "name": "jambe-{}".format(i),
         "conclusion": "success", "started_at": "2026-10-22T10:00:00Z"}
        for i in range(128)
    ]
    pages = {
        "repos/o/r/commits/abc/check-runs?per_page=100": {
            "check_runs": filler[:100],
        },
        "repos/o/r/commits/abc/check-runs?per_page=100&page=2": {
            "check_runs": filler[100:] + [_HEAD_GREEN_PUSH],
        },
        "repos/o/r/commits/main/check-runs?per_page=100": {
            "check_runs": [_MAIN_RED_PUSH],
        },
    }

    def fetch(path):
        if path == "repos/o/r/pulls/42":
            return {"labels": [{"name": merge_dwell.WAIVER_LABEL}],
                    "base": {"sha": "ba5e0000"}}
        if path == "repos/o/r/commits/abc":
            return {"commit": {"committer": {"date": "2026-09-07T11:55:00Z"}}}
        if path == "repos/o/r":
            return {"default_branch": "main"}
        if path == "repos/o/r/pulls/42/commits?per_page=10":
            return []
        if path in pages:
            return pages[path]
        if path == (
            "repos/o/r/actions/workflows/scripts-tests.yml/runs"
            "?branch=main&event=push&status=completed&per_page=10"
        ):
            return {"workflow_runs": []}
        raise AssertionError("chemin inattendu: " + path)

    ok, msg = merge_dwell.check("o/r", "abc", 42, 120.0, now=NOW, fetch=fetch)
    assert ok is True, (
        "le nom-preuve vit en page 2 (129e check-run) : la voie doit s'ouvrir"
    )
    assert "Build Quarto site" in msg


def test_22085_temoin_negatif_pr_non_reparatrice_refusee():
    """Meme label, meme main rouge, mais la PR ne repare rien (l'organe est
    encore rouge a sa tete) -> plancher applique. C'est ce temoin qui
    interdit d'ouvrir la derogation a n'importe quelle PR quand main est
    rouge quelque part."""
    ok, msg = merge_dwell.check(
        "o/r", "abc", 42, 120.0, now=NOW,
        fetch=_pr_with_label_fetch(
            workflow_runs_by_yml={"scripts-tests.yml": []},
            main_check_runs=[_MAIN_RED_PUSH],
            head_check_runs=[dict(_MAIN_RED_PUSH,
                                  id=90003,
                                  started_at="2026-10-22T11:00:00Z")],
        ),
    )
    assert ok is False
    assert "condition non remplie" in msg
    assert msg.startswith("tete du 2026-09-07T11:55:00Z")


def test_22085_organe_absent_a_la_tete_de_la_pr_ne_prouve_rien():
    """Fail-closed : un organe rouge sur main qui n'a AUCUN check-run a la
    tete de la PR (workflow path-filtre, PR qui ne le declenche pas) n'est
    pas une preuve de reparation."""
    ok, msg = merge_dwell.check(
        "o/r", "abc", 42, 120.0, now=NOW,
        fetch=_pr_with_label_fetch(
            workflow_runs_by_yml={"scripts-tests.yml": []},
            main_check_runs=[_MAIN_RED_PUSH],
            head_check_runs=[],
        ),
    )
    assert ok is False
    assert "condition non remplie" in msg


def test_22085_main_vert_les_check_runs_ne_derogent_pas():
    """Controle negatif : aucun organe rouge sur main -> la seconde voie ne
    peut rien ouvrir, meme si la tete de la PR est entierement verte."""
    ok, msg = merge_dwell.check(
        "o/r", "abc", 42, 120.0, now=NOW,
        fetch=_pr_with_label_fetch(
            workflow_runs_by_yml={"scripts-tests.yml": []},
            main_check_runs=[dict(_MAIN_RED_PUSH, conclusion="success")],
            head_check_runs=[_HEAD_GREEN_LIVE_READ],
        ),
    )
    assert ok is False
    assert "condition non remplie" in msg


def test_22085_pli_latest_wins_sur_les_check_runs():
    """Un rouge PERIME (supersede par un vert plus recent) sur la tete de la
    PR ne doit pas fermer la derogation, et un rouge perime sur main ne doit
    pas l'ouvrir : le pli se fait par `started_at`, comme #16765."""
    ok, msg = merge_dwell.check(
        "o/r", "abc", 42, 120.0, now=NOW,
        fetch=_pr_with_label_fetch(
            workflow_runs_by_yml={"scripts-tests.yml": []},
            main_check_runs=[
                dict(_MAIN_RED_PUSH, id=90010,
                     started_at="2026-10-22T09:00:00Z"),
                dict(_MAIN_RED_PUSH, id=90011,
                     started_at="2026-10-22T07:00:00Z"),
            ],
            head_check_runs=[
                dict(_HEAD_GREEN_PUSH, id=90020,
                     started_at="2026-10-22T10:00:00Z"),
                # tentative rouge SUPERSEDEE par le vert ci-dessus
                dict(_MAIN_RED_PUSH, id=90021,
                     started_at="2026-10-22T09:30:00Z"),
            ],
        ),
    )
    assert ok is True
    assert "Build Quarto site" in msg


def test_22085_couleur_illisible_ne_deroge_pas():
    """Fail-closed conserve : une lecture de check-runs qui leve laisse le
    plancher en place -- une couleur illisible ne vaut pas vert."""
    def fetch(path):
        if path == "repos/o/r/pulls/42":
            return {"labels": [{"name": merge_dwell.WAIVER_LABEL}],
                    "base": {"sha": "ba5e0000"}}
        if path == "repos/o/r/commits/abc":
            return {"commit": {"committer": {"date": "2026-09-07T11:55:00Z"}}}
        if path == "repos/o/r":
            return {"default_branch": "main"}
        if path.startswith("repos/o/r/actions/workflows/"):
            return {"workflow_runs": []}
        raise merge_dwell.DwellError("check-runs muets")

    ok, msg = merge_dwell.check("o/r", "abc", 42, 120.0, now=NOW,
                                fetch=fetch)
    assert ok is False
    assert "condition non remplie" in msg


# ---------------------------------------------------------------------------
# #23089 -- un `fetch --depth=1` ne rend jamais superficiel un depot complet
#
# Le chemin est prove sur un clone REEL (bare origin local + clone), pas sur
# un faux `run_git` : c'est le comportement de git qu'il faut epingler.
# ---------------------------------------------------------------------------
def _disposable_repo(tmp_path):
    """(origin bare, clone complet, sha absent du clone).

    Le clone est `--single-branch` : le commit du cote `side` n'y est pas,
    donc `_ensure_commit_present` declenche vraiment un fetch.
    """
    origin = tmp_path / "origin.git"
    work = tmp_path / "work"
    _git_ok(_git(tmp_path, "init", "--bare", "-b", "main", str(origin)), "init bare")
    work.mkdir()
    _git_ok(_git(work, "init", "-b", "main"), "init work")
    _git_ok(_git(work, "config", "user.email", "t@t.invalid"), "config email")
    _git_ok(_git(work, "config", "user.name", "t"), "config name")
    (work / "a.txt").write_text("1\n", encoding="utf-8")
    _git_ok(_git(work, "add", "a.txt"), "add a.txt")
    _git_ok(_git(work, "commit", "-m", "c1"), "commit c1")
    _git_ok(_git(work, "remote", "add", "origin", str(origin)), "remote add")
    _git_ok(_git(work, "push", "-q", "origin", "main"), "push main")
    _git_ok(_git(work, "checkout", "-q", "-b", "side"), "checkout side")
    (work / "s.txt").write_text("s\n", encoding="utf-8")
    _git_ok(_git(work, "add", "s.txt"), "add s.txt")
    _git_ok(_git(work, "commit", "-m", "side"), "commit side")
    side = _git(work, "rev-parse", "HEAD").stdout.strip()
    _git_ok(_git(work, "push", "-q", "origin", "side"), "push side")
    _git_ok(_git(work, "checkout", "-q", "main"), "checkout main")
    _git_ok(_git(work, "branch", "-q", "-D", "side"), "branch -D side")
    clone = tmp_path / "clone"
    _git_ok(
        _git(
            tmp_path, "clone", "-q", "--single-branch", "--branch", "main",
            origin.as_uri(), str(clone),
        ),
        "clone complet",
    )
    _git_ok(_git(clone, "config", "user.email", "t@t.invalid"), "config email clone")
    _git_ok(_git(clone, "config", "user.name", "t"), "config name clone")
    return origin, clone, side


def _spy(calls):
    def run_git(args):
        calls.append(list(args))
        return merge_dwell._default_run_git(args)
    return run_git


def _fetches(calls):
    return [c for c in calls if c and c[0] == "fetch"]


def test_un_clone_complet_reste_complet_apres_ensure_commit_present(
    tmp_path, monkeypatch
):
    """#23089, controle POSITIF : un clone complet ne doit jamais devenir
    superficiel parce qu'un parent absent a ete ramene.

    Le fetch `--depth=1` cree une borne : le depot passe shallow alors que
    son historique etait complet, et les calculs `main..tete` voient alors des
    commits deja merges comme « propres » (faux « stack top », #22244 et
    #22252 rendues BLOCKED sur des squash deja merges le 2026-10-28).
    """
    _origin, clone, side = _disposable_repo(tmp_path)
    monkeypatch.chdir(clone)
    assert merge_dwell._default_run_git(
        ["rev-parse", "--is-shallow-repository"]
    )[1].strip() == "false"
    calls: list[list[str]] = []
    merge_dwell._ensure_commit_present(side, _spy(calls))
    assert merge_dwell._default_run_git(
        ["rev-parse", "--is-shallow-repository"]
    )[1].strip() == "false"
    fetches = _fetches(calls)
    assert fetches, "le commit absent aurait du ete ramene"
    assert "--depth" not in fetches[0], fetches[0]


def test_un_clone_tronque_conserve_le_fetch_en_depth_1(tmp_path, monkeypatch):
    """#23089 : le checkout du gate est shallow PAR CONSTRUCTION -- son
    comportement ne change pas (le fetch reste en `--depth=1`, c'est la
    seule maniere de ramener un commit sans telecharger son histoire)."""
    origin, _clone, side = _disposable_repo(tmp_path)
    shallow = tmp_path / "shallow-clone"
    _git_ok(
        _git(
            tmp_path, "clone", "-q", "--depth=1", "--single-branch",
            "--branch", "main", origin.as_uri(), str(shallow),
        ),
        "clone superficiel",
    )
    monkeypatch.chdir(shallow)
    assert merge_dwell._default_run_git(
        ["rev-parse", "--is-shallow-repository"]
    )[1].strip() == "true"
    calls: list[list[str]] = []
    merge_dwell._ensure_commit_present(side, _spy(calls))
    fetches = _fetches(calls)
    assert fetches, "le commit absent aurait du ete ramene"
    assert "--depth=1" in fetches[0], fetches[0]


def test_des_bornes_etrangeres_ne_declenchent_pas_le_fetch_en_depth_1(
    tmp_path, monkeypatch
):
    """#23089 (precision du coordinateur, mesuree sur ai-01) : un
    `.git/shallow` qui ne porte que des bornes ETRANGERES a l'historique de
    la base ne tronque PAS cet historique.

    Le booleen `is-shallow-repository` reste `true` en permanence dans cet
    etat -- une garde fondee sur ce booleen seul ne protegerait rien. Le
    predicat mesure donc l'ANCESTRE de la base, pas le booleen.
    """
    _origin, clone, side = _disposable_repo(tmp_path)
    monkeypatch.chdir(clone)
    (clone / ".git" / "shallow").write_text(side + "\n", encoding="utf-8")
    assert merge_dwell._default_run_git(
        ["rev-parse", "--is-shallow-repository"]
    )[1].strip() == "true"
    assert merge_dwell.base_history_truncated() is False
    calls: list[list[str]] = []
    merge_dwell._ensure_commit_present(side, _spy(calls))
    fetches = _fetches(calls)
    assert fetches, "le commit absent aurait du ete ramene"
    assert "--depth" not in fetches[0], fetches[0]


def test_le_predicat_dit_tronque_quand_la_borne_tranche_la_base(
    tmp_path, monkeypatch
):
    """Controle negatif du predicat : une borne qui EST un ancetre de la
    base tronque reellement l'historique de la base -- c'est elle qui doit
    etre vue, sinon la porte pile mesurerait sur une histoire incomplete."""
    origin, _clone, side = _disposable_repo(tmp_path)
    shallow = tmp_path / "shallow-clone"
    _git(
        tmp_path, "clone", "-q", "--depth=1", "--single-branch",
        "--branch", "main", origin.as_uri(), str(shallow),
    )
    monkeypatch.chdir(shallow)
    assert merge_dwell.base_history_truncated() is True
    # la borne declaree n'est pas un ancetre de la base : le predicat dit
    # non, meme avec un `.git/shallow` non vide.
    (shallow / ".git" / "shallow").write_text(side + "\n", encoding="utf-8")
    assert merge_dwell.base_history_truncated() is False


def test_les_racines_shallow_mortes_sont_retirees(tmp_path, monkeypatch):
    """#23089 : une racine shallow que aucune ref ne contient et dont le
    parent est absent du depot ne masque rien -- elle rend pourtant le depot
    "shallow" en permanence (le booleen `is-shallow-repository` reste
    `true`), et toute garde fondee sur ce booleen croit l'historique tronque.

    Le retrait ne change ni les refs ni l'historique de la base : seule la
    reponse "shallow" du depot change.
    """
    origin, clone, _side = _disposable_repo(tmp_path)
    # un commit etranger a l'historique de main, dont le parent n'existe pas
    # dans le depot : c'est la signature d'un `fetch --depth=1` d'un SHA
    # etranger (le defaut que #23089 corrige).
    work = tmp_path / "work"
    _git_ok(_git(work, "checkout", "-q", "-b", "orphan"), "checkout orphan")
    _git_ok(_git(work, "checkout", "-q", "--orphan", "orpheline"), "orphan")
    _git_ok(_git(work, "rm", "-rq", "--cached", "."), "rm cached")
    (work / "o.txt").write_text("o\n", encoding="utf-8")
    _git_ok(_git(work, "add", "o.txt"), "add o.txt")
    _git_ok(_git(work, "commit", "-m", "orpheline"), "commit orpheline")
    # un second commit : son parent (la racine orpheline) n'existe pas dans
    # le clone, qui nefetchera que lui.
    (work / "o2.txt").write_text("o2\n", encoding="utf-8")
    _git_ok(_git(work, "add", "o2.txt"), "add o2.txt")
    _git_ok(_git(work, "commit", "-m", "orpheline 2"), "commit orpheline 2")
    _git_ok(_git(work, "push", "-q", "origin", "orpheline"), "push orpheline")
    foreign = _git(work, "rev-parse", "HEAD").stdout.strip()
    monkeypatch.chdir(clone)
    _git_ok(_git(clone, "fetch", "--depth=1", "--quiet", "origin", foreign),
            "fetch etranger")
    assert merge_dwell._default_run_git(
        ["rev-parse", "--is-shallow-repository"]
    )[1].strip() == "true"
    before = _git(clone, "for-each-ref", "--format=%(refname)").stdout
    main_before = _git(clone, "rev-list", "--count",
                       "refs/remotes/origin/main").stdout.strip()
    dead = merge_dwell.prune_dead_shallow_roots()
    assert dead == [foreign]
    assert merge_dwell._default_run_git(
        ["rev-parse", "--is-shallow-repository"]
    )[1].strip() == "false"
    after = _git(clone, "for-each-ref", "--format=%(refname)").stdout
    assert after == before, "le retrait ne doit toucher aucune ref"
    assert _git(clone, "rev-list", "--count",
                "refs/remotes/origin/main").stdout.strip() == main_before


def test_une_racine_shallow_vivante_n_est_pas_retiree(tmp_path, monkeypatch):
    """Controle negatif : la racine d'un clone superficiel legitime (le tip
    de `main`, contenu par `origin/main`) est VIVANTE -- elle tronque
    reellement l'historique de la base. Le retrait ne la touche pas."""
    origin, _clone, _side = _disposable_repo(tmp_path)
    shallow = tmp_path / "shallow-clone"
    _git_ok(
        _git(
            tmp_path, "clone", "-q", "--depth=1", "--single-branch",
            "--branch", "main", origin.as_uri(), str(shallow),
        ),
        "clone superficiel",
    )
    monkeypatch.chdir(shallow)
    assert merge_dwell._default_run_git(
        ["rev-parse", "--is-shallow-repository"]
    )[1].strip() == "true"
    assert merge_dwell.prune_dead_shallow_roots() == []
    assert merge_dwell._default_run_git(
        ["rev-parse", "--is-shallow-repository"]
    )[1].strip() == "true"


def _foreign_shallow_boundary(tmp_path, origin, clone):
    """Cree dans `clone` une racine shallow dont le parent est ABSENT, et
    renvoie son sha.

    C'est la signature d'un `fetch --depth=1 <sha>` d'un commit etranger a
    l'historique local (#23089) : le parent du commit n'est pas dans le
    depot, et aucune ref locale ne contient le commit (un fetch par sha
    n'ecrit que `FETCH_HEAD`, que `for-each-ref` ne voit pas).
    """
    work = tmp_path / "work"
    _git_ok(_git(work, "checkout", "-q", "--orphan", "orpheline"), "orphan")
    _git_ok(_git(work, "rm", "-rq", "--cached", "."), "rm cached")
    (work / "o.txt").write_text("o\n", encoding="utf-8")
    _git_ok(_git(work, "add", "o.txt"), "add o.txt")
    _git_ok(_git(work, "commit", "-m", "orpheline"), "commit orpheline")
    (work / "o2.txt").write_text("o2\n", encoding="utf-8")
    _git_ok(_git(work, "add", "o2.txt"), "add o2.txt")
    _git_ok(_git(work, "commit", "-m", "orpheline 2"), "commit orpheline 2")
    _git_ok(_git(work, "push", "-q", "origin", "orpheline"), "push orpheline")
    foreign = _git(work, "rev-parse", "HEAD").stdout.strip()
    _git_ok(
        _git(clone, "fetch", "--depth=1", "--quiet", "origin", foreign),
        "fetch etranger",
    )
    return foreign


def test_une_borne_atteinte_par_un_head_detache_survit(tmp_path, monkeypatch):
    """#23110 : une borne atteinte par un HEAD DETACHE, sans aucune ref ni
    aucune entree de reflog, n'est PAS morte.

    Le critere d'avant ne regardait que `for-each-ref` : il la declarait morte
    et la retirait du `.git/shallow`, coupant le parcours d'historique que ce
    HEAD porte encore. Le HEAD detache est le seul temoin laisse par le
    scenario, donc c'est bien le critere elargi qui le sauve.
    """
    origin, clone, _side = _disposable_repo(tmp_path)
    foreign = _foreign_shallow_boundary(tmp_path, origin, clone)
    monkeypatch.chdir(clone)
    _git_ok(_git(clone, "checkout", "-q", "--detach", foreign), "detach")
    _git_ok(
        _git(clone, "reflog", "expire", "--expire=now", "--all"),
        "expire reflogs",
    )
    assert _git(
        clone, "for-each-ref", "--contains", foreign, "--format=%(refname)"
    ).stdout.strip() == ""
    assert merge_dwell.prune_dead_shallow_roots() == []
    assert merge_dwell._default_run_git(
        ["rev-parse", "--is-shallow-repository"]
    )[1].strip() == "true"


def test_une_borne_atteinte_par_le_head_d_un_worktree_lie_survit(
    tmp_path, monkeypatch
):
    """#23110 : une borne atteinte par le HEAD d'un worktree LIE survit.

    Ni les refs, ni le HEAD du depot courant, ni les reflogs n'atteignent
    cette borne : seul `git worktree list --porcelain` (et le `rev-parse HEAD`
    du worktree) la voit. C'est le troisieme temoin demande par la reserve.
    """
    origin, clone, _side = _disposable_repo(tmp_path)
    foreign = _foreign_shallow_boundary(tmp_path, origin, clone)
    monkeypatch.chdir(clone)
    linked = tmp_path / "linked"
    _git_ok(
        _git(clone, "worktree", "add", "--detach", str(linked), foreign),
        "worktree add --detach",
    )
    _git_ok(
        _git(clone, "reflog", "expire", "--expire=now", "--all"),
        "expire reflogs",
    )
    # Le reflog du worktree lie vit dans son propre gitdir : il faut le
    # retirer aussi pour que le HEAD du worktree soit le seul temoin.
    for logs in (clone / ".git" / "worktrees").glob("*/logs"):
        shutil.rmtree(logs)
    assert _git(
        clone, "for-each-ref", "--contains", foreign, "--format=%(refname)"
    ).stdout.strip() == ""
    assert _git(clone, "rev-parse", "HEAD").stdout.strip() != foreign
    assert merge_dwell.prune_dead_shallow_roots() == []


def test_une_frontiere_dont_l_ascendance_est_presente_est_retiree(
    tmp_path, monkeypatch
):
    """#23089, option (a) du coordinateur, mesuree sur ai-01 le 2026-11-01 :
    une frontiere shallow dont le parent EST present et dont l'ascendance
    complete est lisible ne masque rien -- son retrait ne coupe aucun
    parcours.

    C'est la forme que prend un depot apres un `git fetch --unshallow` qui
    laisse en place des frontieres ETRANGERES : le `.git/shallow` du clone du
    coordinateur portait six frontieres de cette sorte, **toutes** avec leur
    parent present. L'ancien critere les gardait donc toutes, `--prune-shallow`
    rendait 0 et `is-shallow-repository` restait `true` pour toujours.
    """
    origin, clone, _side = _disposable_repo(tmp_path)
    work = tmp_path / "work"
    _git_ok(_git(work, "checkout", "-q", "--orphan", "orpheline"), "orphan")
    _git_ok(_git(work, "rm", "-rq", "--cached", "."), "rm cached")
    (work / "o.txt").write_text("o\n", encoding="utf-8")
    _git_ok(_git(work, "add", "o.txt"), "add o.txt")
    _git_ok(_git(work, "commit", "-m", "racine orpheline"), "commit racine")
    (work / "o2.txt").write_text("o2\n", encoding="utf-8")
    _git_ok(_git(work, "add", "o2.txt"), "add o2.txt")
    _git_ok(_git(work, "commit", "-m", "orpheline 2"), "commit orpheline 2")
    _git_ok(_git(work, "push", "-q", "origin", "orpheline"), "push orpheline")
    tip = _git(work, "rev-parse", "HEAD").stdout.strip()
    monkeypatch.chdir(clone)
    # fetch COMPLET (aucun `--depth`) : le parent et toute l'ascendance
    # arrivent dans la base d'objets. Un fetch par nom de branche n'ecrit que
    # `FETCH_HEAD` dans un clone `--single-branch` : aucune ref ne contient le
    # sommet, et aucun reflog ne l'atteint.
    _git_ok(_git(clone, "fetch", "-q", "origin", "orpheline"), "fetch complet")
    assert _git(clone, "cat-file", "-e", tip + "^^{commit}").returncode == 0, (
        "le parent doit etre present : c'est la forme mesuree sur ai-01"
    )
    (clone / ".git" / "shallow").write_text(tip + "\n", encoding="utf-8")
    assert merge_dwell._default_run_git(
        ["rev-parse", "--is-shallow-repository"]
    )[1].strip() == "true"
    assert merge_dwell._ancestry_readable(tip, merge_dwell._default_run_git) is True
    assert merge_dwell.prune_dead_shallow_roots() == [tip]
    assert merge_dwell._default_run_git(
        ["rev-parse", "--is-shallow-repository"]
    )[1].strip() == "false"


def test_un_parent_present_mais_une_ascendance_illisible_garde_la_frontiere(
    tmp_path, monkeypatch
):
    """#23089, controle NEGATIF de l'option (a) : le parent est present, mais
    l'ascendance au-dela ne l'est pas. La frontiere masque encore une histoire
    tronquee -- elle est GARDEE.

    Sans ce controle, la fonction retirerait toute frontiere dont le seul
    premier parent est present, et exposerait un `git log` a un objet absent.
    """
    origin, clone, _side = _disposable_repo(tmp_path)
    work = tmp_path / "work"
    _git_ok(_git(work, "checkout", "-q", "--orphan", "orpheline"), "orphan")
    _git_ok(_git(work, "rm", "-rq", "--cached", "."), "rm cached")
    (work / "o0.txt").write_text("o0\n", encoding="utf-8")
    _git_ok(_git(work, "add", "o0.txt"), "add o0.txt")
    _git_ok(_git(work, "commit", "-m", "racine orpheline"), "commit racine")
    (work / "o1.txt").write_text("o1\n", encoding="utf-8")
    _git_ok(_git(work, "add", "o1.txt"), "add o1.txt")
    _git_ok(_git(work, "commit", "-m", "orpheline 1"), "commit orpheline 1")
    middle = _git(work, "rev-parse", "HEAD").stdout.strip()
    (work / "o2.txt").write_text("o2\n", encoding="utf-8")
    _git_ok(_git(work, "add", "o2.txt"), "add o2.txt")
    _git_ok(_git(work, "commit", "-m", "orpheline 2"), "commit orpheline 2")
    tip = _git(work, "rev-parse", "HEAD").stdout.strip()
    _git_ok(_git(work, "push", "-q", "origin", "orpheline"), "push orpheline")
    monkeypatch.chdir(clone)
    # Deux fetches bornes : le sommet ET son parent arrivent, la racine de la
    # chaine reste absente du depot.
    _git_ok(
        _git(clone, "fetch", "--depth=1", "--quiet", "origin", tip),
        "fetch sommet",
    )
    _git_ok(
        _git(clone, "fetch", "--depth=1", "--quiet", "origin", middle),
        "fetch parent",
    )
    # la frontiere declaree ne porte QUE le sommet : son parent est present,
    # la frontiere parente (que le fetch aurait ecrite) n'y est plus.
    (clone / ".git" / "shallow").write_text(tip + "\n", encoding="utf-8")
    # `tip^^` ne traverse pas un graft : le parent se lit dans l'OBJET commit.
    raw_parents = merge_dwell._raw_parents(tip, merge_dwell._default_run_git)
    assert raw_parents == [middle]
    assert _git(clone, "cat-file", "-e", middle + "^{commit}").returncode == 0
    assert merge_dwell._ancestry_readable(tip, merge_dwell._default_run_git) is False
    assert merge_dwell.prune_dead_shallow_roots() == []
    assert merge_dwell._default_run_git(
        ["rev-parse", "--is-shallow-repository"]
    )[1].strip() == "true"


class _GrapheSimule:
    """`run_git` simule : un graphe de commits + les frontieres de graft.

    Permet d'encoder une topologie que git ne fabrique pas commodement --
    une frontiere de FUSION dont un seul cote est complet, par exemple --
    sans dependre de la forme que `git fetch --depth` veut bien produire.
    `rev-list --max-parents=0` honore les grafts : il s'arrete sur une
    frontiere et la rend comme racine, exactement comme le vrai git.
    """

    def __init__(self, parents, grafts):
        self.parents = parents  # sha -> [parents bruts]
        self.grafts = set(grafts)

    def __call__(self, args):
        if list(args[:2]) == ["cat-file", "commit"]:
            sha = args[2]
            if sha not in self.parents:
                return 1, ""  # objet absent de la base
            nl = chr(10)
            body = "".join("parent %s%s" % (q, nl) for q in self.parents[sha])
            return 0, "tree 0000%s%s%s" % (nl, body, nl)
        if list(args[:2]) == ["rev-list", "--max-parents=0"]:
            sommet = args[2]
            vus, racines, pile = set(), [], [sommet]
            while pile:
                courant = pile.pop()
                if courant in vus:
                    continue
                vus.add(courant)
                if courant not in self.parents:
                    return 128, ""  # objet absent : lecture refusee
                if courant in self.grafts:
                    racines.append(courant)  # le graft coupe ici
                    continue
                ps = self.parents[courant]
                if not ps:
                    racines.append(courant)
                else:
                    pile.extend(ps)
            return 0, chr(10).join(racines) + chr(10)
        return 1, ""


def test_une_frontiere_de_fusion_a_un_seul_cote_tronque_est_gardee():
    """#23089, review du coordinateur (2026-11-01) : le retour anticipe.

    Une frontiere de FUSION `M` porte deux parents bruts, `P0` et `P1`.
    `P1` remonte a une vraie racine ; `P0` s'appuie sur `G0`, dont le parent
    n'est plus dans la base. La premiere version rendait `True` des que `P1`
    atteignait sa racine, sans avoir parcouru `P0` -- donc en retirant une
    frontiere dont l'ascendance est tronquee, c'est-a-dire le defaut meme que
    `_raw_parents` avait ete ecrit pour couvrir.
    """
    graphe = _GrapheSimule(
        {
            "P1": ["R1"],
            "R1": [],
            "P0": ["G0"],
            "G0": ["ABSENT"],
            "M": ["P0", "P1"],
        },
        grafts={"M", "P0"},
    )
    assert merge_dwell._ancestry_readable("M", graphe) is False


def test_un_lot_de_racines_dont_une_est_complete_est_garde():
    """#23089, second cas du coordinateur : un LOT de racines heterogene.

    Un seul bond rend `R` (vraie racine) et `S2` (frontiere dont le parent
    manque). Rendre `True` parce que `R` est une vraie racine ignorerait
    `S2` : la frontiere doit etre gardee.
    """
    graphe = _GrapheSimule(
        {
            "R": [],
            "S2": ["ABSENT"],
            "T": ["R", "S2"],
        },
        grafts={"S2"},
    )
    assert merge_dwell._ancestry_readable("T", graphe) is False


def test_un_graphe_entierement_lisible_rend_vrai():
    """Controle POSITIF des deux cas precedents : sans trou, la fonction rend
    `True` et la frontiere est bien retiree. Sans lui, les deux tests
    ci-dessus passeraient aussi sur une fonction qui rend toujours `False`.
    """
    graphe = _GrapheSimule(
        {
            "R1": [],
            "R2": [],
            "P0": ["R2"],
            "P1": ["R1"],
            "M": ["P0", "P1"],
        },
        grafts={"M"},
    )
    assert merge_dwell._ancestry_readable("M", graphe) is True


# --- 10. #32470 -- la derogation lit `main` au grain du CHECK-RUN -----------

#: Sequence REELLE du 16/12/2026 (#32470), rejouee telle quelle :
#:
#: - 10:16Z : la sentinelle `main-red` pose la retenue globale
#:   `0 main-red-sentinel sha=b0584ae3fcc` -- elle lit le check-run
#:   `Scripts Tests (CPU) (3)` en `failure`, un job TERMINE dans un run
#:   encore `queued` (saturation des runners) ;
#: - 10:23Z : la porte DWELL, au grain des RUNS, ne voit que des runs
#:   `cancelled` (concurrence du workflow en passe de merge) -> couleur
#:   ILLISIBLE -> derogation fermee, plancher applique a la PR qui reparait
#:   `main` (#32460) ;
#: - le commit de tete `58c7838` n'a pas encore de verdict.
#:
#: Le grain du check-run lit ce que la sentinelle lit : le verdict TERMINE
#: d'une jambe, meme si le run qui la porte n'est pas conclu.
_HEAD_SHA = "58c7838e1588a"
_RED_SHA = "b0584ae3fcc4d"
_GREEN_SHA = "0f1e2d3c4b5a"


def _leg(name, conclusion, status="completed",
         started_at="2026-12-16T10:12:00Z"):
    """Un check-run de job en matrice (`Scripts Tests (CPU) (n)`)."""
    return {"name": name, "conclusion": conclusion, "status": status,
            "started_at": started_at, "id": 42}


#: Les runs visibles au grain des runs : le run ROUGE n'y est pas (il etait
#: encore `queued`, donc absent d'une lecture `status=completed`), et les
#: suivants etaient `cancelled`.
_CANCELLED_RUNS = [
    {"id": 37225475490, "name": "Scripts & Notebook-Tools Tests",
     "conclusion": "cancelled", "created_at": "2026-12-16T10:18:00Z",
     "html_url": "https://github.com/o/r/actions/runs/37225475490"},
    {"id": 37225454684, "name": "Scripts & Notebook-Tools Tests",
     "conclusion": "cancelled", "created_at": "2026-12-16T10:17:00Z",
     "html_url": "https://github.com/o/r/actions/runs/37225454684"},
]


def _sequence_32470_fetch():
    """La sequence mesuree, servie par le stub labelle."""
    return _pr_with_label_fetch(
        workflow_runs=_CANCELLED_RUNS,
        main_history=[_HEAD_SHA, _RED_SHA],
        history_check_runs={
            _HEAD_SHA: [_leg("Scripts Tests (CPU) (1)", "", status="in_progress")],
            _RED_SHA: [_leg("Scripts Tests (CPU) (3)", "failure")],
        },
    )


def test_32470_run_queued_avec_un_job_failure_ouvre_la_derogation():
    """Le grain des runs ne rend aucune couleur ; le grain du check-run voit
    le `failure` d'un job TERMINE dans un run encore `queued`."""
    motif = merge_dwell._main_red_motif("o/r", fetch=_sequence_32470_fetch())
    assert motif is not None
    assert "Scripts Tests (CPU) (3)" in motif
    assert _RED_SHA[:9] in motif


def test_32470_temoin_avant_le_correctif_la_derogation_reste_fermee():
    """Le TEMOIN : le grain des runs SEUL (le comportement d'avant) ne voit
    rien sur la MEME sequence. C'est ce qui fait la preuve -- avant, la
    derogation restait fermee ; apres, elle s'ouvre."""
    assert merge_dwell._main_red_motif(
        "o/r", fetch=_sequence_32470_fetch(), checkrun_grain=False
    ) is None


def test_32470_legende_verte_ferme_la_derogation():
    """Controle NEGATIF : une jambe VERTE sur le commit juge ferme la
    lecture -- le verdict le plus frais l'emporte, un rouge plus ancien
    n'est pas un rouge de `main`."""
    fetch = _pr_with_label_fetch(
        workflow_runs=_CANCELLED_RUNS,
        main_history=[_GREEN_SHA, _RED_SHA],
        history_check_runs={
            _GREEN_SHA: [_leg("Scripts Tests (CPU) (1)", "success")],
            _RED_SHA: [_leg("Scripts Tests (CPU) (3)", "failure")],
        },
    )
    assert merge_dwell._main_red_motif("o/r", fetch=fetch) is None


def test_32470_legende_cancelled_remonte_au_commit_precedent():
    """Une jambe terminee SANS verdict de code est de l'INFRA : le verdict
    remonte au commit precedent, comme dans la sentinelle."""
    fetch = _pr_with_label_fetch(
        workflow_runs=_CANCELLED_RUNS,
        main_history=[_HEAD_SHA, _GREEN_SHA],
        history_check_runs={
            _HEAD_SHA: [_leg("Scripts Tests (CPU) (1)", "cancelled")],
            _GREEN_SHA: [_leg("Scripts Tests (CPU) (1)", "success")],
        },
    )
    assert merge_dwell._main_red_motif("o/r", fetch=fetch) is None


def test_32470_lecture_muette_ne_donne_pas_de_rouge():
    """Fail-closed : une API muette ne prouve pas un rouge."""
    def fetch(path):
        if path == "repos/o/r":
            return {"default_branch": "main"}
        if "/actions/workflows/" in path:
            return {"workflow_runs": []}
        raise merge_dwell.DwellError("API muette")
    assert merge_dwell._main_red_motif("o/r", fetch=fetch) is None


def test_32470_le_grain_des_runs_prime_quand_il_voit_un_rouge():
    """Le grain des runs garde la priorite : son message ne change pas."""
    fetch = _pr_with_label_fetch(
        workflow_runs=[
            {"id": 37225392464, "name": "Scripts & Notebook-Tools Tests",
             "conclusion": "failure", "created_at": "2026-12-16T10:00:00Z",
             "html_url": "https://github.com/o/r/actions/runs/37225392464"},
        ],
        main_history=[_HEAD_SHA, _RED_SHA],
        history_check_runs={
            _HEAD_SHA: [_leg("Scripts Tests (CPU) (1)", "", status="in_progress")],
            _RED_SHA: [_leg("Scripts Tests (CPU) (3)", "failure")],
        },
    )
    motif = merge_dwell._main_red_motif("o/r", fetch=fetch)
    assert motif == (
        "main rouge: workflow `Scripts & Notebook-Tools Tests` en echec "
        "sur main (run 37225392464)"
    )


def test_32470_la_porte_leve_le_plancher_bout_en_bout():
    """BOUT EN BOUT : la PR porte le label, `main` est rouge au grain du
    check-run -> le plancher est leve, et le motif vit dans le message."""
    ok, msg = merge_dwell.check(
        "o/r", "abc", 42, 120.0, now=NOW, fetch=_sequence_32470_fetch(),
    )
    assert ok is True
    assert "dwell leve par le label" in msg
    assert "main rouge: check `Scripts Tests (CPU) (3)`" in msg


def test_32470_bout_en_bout_main_vert_garde_le_plancher():
    """Controle NEGATIF bout en bout : `main` vert au grain du check-run ->
    le plancher reste applique (le label seul ne leve rien)."""
    fetch = _pr_with_label_fetch(
        workflow_runs=_CANCELLED_RUNS,
        main_history=[_GREEN_SHA, _RED_SHA],
        history_check_runs={
            _GREEN_SHA: [_leg("Scripts Tests (CPU) (1)", "success")],
            _RED_SHA: [_leg("Scripts Tests (CPU) (3)", "failure")],
        },
    )
    ok, msg = merge_dwell.check(
        "o/r", "abc", 42, 120.0, now=NOW, fetch=fetch,
    )
    assert ok is False
    assert "condition non remplie" in msg


# --------------------------------------------------------------------------
# #32479 -- les trois corrections de la revue du coordinateur du
# 2026-12-17 07:32Z (reserve CHANGES_REQUESTED 6395883083 -> 6401xxxx).
# --------------------------------------------------------------------------
#: La MEME sequence reelle du 16/12, servie par un stub qui peut rendre
#: la lecture d'un commit IMPOSSIBLE -- et une jambe dont la conclusion
#: est posee sans que la jambe soit terminee.
def _fetch_32479(check_runs_by_sha, unreadable_sha=None):
    def fetch(path):
        if path == "repos/o/r":
            return {"default_branch": "main"}
        if path == ("repos/o/r/actions/workflows/scripts-tests.yml/runs"
                    "?branch=main&event=push&status=completed&per_page=10"):
            return {"workflow_runs": list(_CANCELLED_RUNS)}
        if path == "repos/o/r/commits?sha=main&per_page=20":
            return [{"sha": sha} for sha in check_runs_by_sha]
        for sha, runs in check_runs_by_sha.items():
            if path == "repos/o/r/commits/{}/check-runs?per_page=100".format(sha):
                if sha == unreadable_sha:
                    raise merge_dwell.DwellError("lecture impossible")
                return {"check_runs": list(runs)}
        raise AssertionError("chemin inattendu: " + path)
    return fetch


def test_32479_une_legende_non_terminee_n_est_pas_rouge():
    """Une jambe EN COURS ne porte pas de verdict : `conclusion: failure`
    sans `status: completed` est un etat transitoire, pas un rouge. Avant
    la correction, l'organe lisait ce payload comme un rouge de `main`.

    Temoin : le meme payload rendait un motif AVANT (l'organe ne
    regardait que `conclusion`) et n'en rend aucun APRES.
    """
    fetch = _fetch_32479({
        _HEAD_SHA: [_leg("Scripts Tests (CPU) (1)", "failure", status="in_progress")],
    })
    assert merge_dwell._main_red_motif("o/r", fetch=fetch) is None


def test_32479_lecture_impossible_du_commit_recent_ferme_la_derogation():
    """Une lecture API IMPOSSIBLE sur le commit recent n'ouvre pas la
    derogation : on ne remonte pas vers un commit plus ancien, sinon un
    VIEUX rouge ouvrirait la porte sur une lecture perdue.

    Temoin : avant la correction, l'organe remontait au commit rouge
    suivant et rendait un motif ; apres, il n'en rend aucun.
    """
    fetch = _fetch_32479({
        _HEAD_SHA: [],
        _RED_SHA: [_leg("Scripts Tests (CPU) (3)", "failure")],
    }, unreadable_sha=_HEAD_SHA)
    assert merge_dwell._main_red_motif("o/r", fetch=fetch) is None


def test_32479_le_motif_nomme_le_check_declare():
    """Le motif du grain du check-run nomme le CHECK ; l'organe rend le nom
    DECLARE du job, pour qu'un consommateur puisse propager le rouge a ce
    check sans recopier le format du motif. Le motif du grain des RUNS ne
    nomme pas de check : il rend None."""
    motif = merge_dwell._main_red_motif("o/r", fetch=_sequence_32470_fetch())
    assert motif is not None
    assert merge_dwell.main_red_declared_check(motif) == "Scripts Tests (CPU)"
    motif_runs = (
        "main rouge: workflow `Scripts & Notebook-Tools Tests` en echec "
        "sur main (run 37225392464)"
    )
    assert merge_dwell.main_red_declared_check(motif_runs) is None
    assert merge_dwell.main_red_declared_check(None) is None
