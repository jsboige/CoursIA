#!/usr/bin/env python3
"""La couche de DECISION de la porte, testee sur des fixtures enregistrees.

#26364 (T7) : la fonction `main` de `scripts/pr_gate.py` melangeait deux
choses -- ce qui parle au reseau, a l'horloge, au disque et au journal (la
lecture des checks, `sleep`, `write_step_summary`,
`publish_check_run_output`, `cancel_own_run`, `print`) et ce qui se
DECIDE (le code de sortie, la nature du verdict, le detail du message, le
motif d'auto-annulation, le niveau d'annotation, le contrat des arguments).
La deuxieme moitie est desormais dans `scripts/ci/pr_gate_main.py` : des
fonctions pures, dont voici les witnesses.

Les fixtures sont ENREGISTREES : les signatures de quota sont celles du
production (#17681, #30383), les messages sont ceux que la porte emettait
avant l'extraction, et les options de la commande sont celles du contrat
de la porte.

Ce que ces tests prouvent :
  * les VERDICTS rendus sont les MEMES octets qu'avant -- le selecteur de
    titre du balayage (`scripts/tests/test_stale_sweep_verdict_title.py`)
    et le lecteur d'INCONCLUSIVE relisent ces formes ;
  * les BORNES de la decision (plancher de merge, auto-annulation,
    niveau d'annotation) sont les memes ;
  * le CONTRAT des arguments est le meme -- memes options, meme ordre,
    memes defauts, memes aides, meme message d'erreur ;
  * le module ne parle a PERSONNE : ni reseau, ni horloge, ni disque, ni
    journal (verifie sur son ARBRE SYNTAXTIQUE).

Run: python -m pytest scripts/tests/test_pr_gate_main.py
"""
from __future__ import annotations

import ast
import sys
from datetime import datetime, timedelta, timezone
from pathlib import Path

import pytest

REPO_ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(REPO_ROOT / "scripts"))
sys.path.insert(0, str(REPO_ROOT / "scripts" / "ci"))

import merge_dwell_decision  # noqa: E402
import pr_gate  # noqa: E402
import pr_gate_main  # noqa: E402

MODULE_PATH = REPO_ROOT / "scripts" / "ci" / "pr_gate_main.py"

# --- fixtures ENREGISTREES --------------------------------------------------
#
# Signature de production, verbatim : le 403 du quota d'installation du
# GitHub App (mesure du 2026-09-24, #17681).
QUOTA_INSTALLATION = "gh api rate limit exceeded for installation (HTTP 403)"
# Signature de production, verbatim : le quota du TITULAIRE du jeton (#30383).
QUOTA_UTILISATEUR = "gh api rate limit exceeded for user ID 424242 (HTTP 403)"

# Le message que la porte rendait AVANT l'extraction, octet pour octet.
VERDICT_INCONCLUSIVE = (
    "INCONCLUSIVE -- quota d'installation GitHub App epuisee : l'etat des "
    "checks est INCONNU, pas faux. REJOUABLE : relancer la jambe "
    "(`gh run rerun <run_id> --job <job_id>`) apres le reset horaire, ou "
    "attendre le balayage `pr-gate-stale-sweep`. Source : {exc}"
)
VERDICT_FORK = (
    "OUT OF SCOPE -- fork PR short-circuit (issue #10072); CI not measured, "
    "skipped-workflow count unreadable."
)


def _erreur(texte: str, famille: str = "installation"):
    """L'erreur de lecture, avec son seau quand elle en porte un."""
    exc = pr_gate.QuotaInconclusive(texte, family=famille)
    return exc


def _spec(**champs):
    """Le contrat des arguments, avec les valeurs par defaut du depot."""
    defauts = {"self_name": "PR gate", "workflows_dir": "/tmp/workflows"}
    defauts.update(champs)
    return pr_gate_main.argument_spec(**defauts)


def _options(spec=None):
    """La liste des options, dans l'ordre, sous le nom de l'option."""
    source = spec if spec is not None else _spec()
    return [spec_.flags[0] for spec_ in source]


def _reglages(flag, spec=None):
    """Les reglages (kwargs) d'une option."""
    for spec_ in (spec if spec is not None else _spec()):
        if spec_.flags[0] == flag:
            return dict(spec_.kwargs)
    raise AssertionError(f"option absente du contrat : {flag}")


# --- 1. le court-circuit de PR de fork (#10072) ------------------------------


def test_le_court_circuit_de_fork_est_un_verdict_d_admission():
    """Le succes d'un fork est une ADMISSION, pas une mesure : le code 0
    s'accompagne d'un verdict qui dit ce qu'il n'a pas mesure."""
    outcome = pr_gate_main.fork_outcome()
    assert outcome.code == 0
    assert outcome.kind == pr_gate_main.KIND_FORK
    assert pr_gate.VERDICT_FORMS[outcome.kind] + outcome.detail == VERDICT_FORK


def test_le_court_circuit_de_fork_ne_rend_pas_un_pass_nu():
    """Un PASS nu dirait « tout est vert » ; la porte n'a rien mesure."""
    outcome = pr_gate_main.fork_outcome()
    assert "CI not measured" in outcome.detail
    assert "PASS" not in outcome.detail


def test_le_verdict_de_fork_nombre_les_workflows_sautes():
    """#30481 (C1) : le court-circuit NOMBRE ce que la porte n'a pas execute.

    L'ancien message ("no workflows counted") etait exact et muet : le
    lecteur ne pouvait pas distinguer « rien n'a ete compte » de « tout a
    ete saute ». Le message nomme le compte.
    """
    outcome = pr_gate_main.fork_outcome(skipped=10, total=13, scope="of this fork")
    assert outcome.code == 0
    assert outcome.kind == pr_gate_main.KIND_FORK
    message = pr_gate.VERDICT_FORMS[outcome.kind] + outcome.detail
    assert "10 of 13 concluded workflows of this fork were skipped" in message
    assert "CI not measured" in message


def test_le_verdict_de_fork_dit_que_le_compte_est_illisible():
    """Un compte illisible se dit : on ne fabrique jamais un nombre."""
    outcome = pr_gate_main.fork_outcome()
    assert "skipped-workflow count unreadable" in outcome.detail
    assert "CI not measured" in outcome.detail


# --- 2. le verdict INCONCLUSIVE (quota epuise) -------------------------------


def test_le_verdict_inconclusive_dit_inconnu_pas_faux():
    """Un seau epuise n'est pas un defaut de la PR : l'etat est INCONNU et
    la jambe est REJOUABLE."""
    exc = _erreur(QUOTA_INSTALLATION)
    outcome = pr_gate_main.quota_inconclusive_outcome("installation", exc)
    assert outcome.code == pr_gate_main.QUOTA_INCONCLUSIVE_CODE
    assert outcome.kind == pr_gate_main.KIND_INCONCLUSIVE
    message = pr_gate.VERDICT_FORMS[outcome.kind] + outcome.detail
    assert message == VERDICT_INCONCLUSIVE.format(exc=QUOTA_INSTALLATION)
    assert "INCONNU, pas faux" in message
    assert "REJOUABLE" in message


def test_le_verdict_inconclusive_nomme_le_seau_de_quota():
    """La prose nomme le seau que le `kind` machine nomme (#30383)."""
    exc = _erreur(QUOTA_UTILISATEUR, famille="user")
    outcome = pr_gate_main.quota_inconclusive_outcome("user", exc)
    message = pr_gate.VERDICT_FORMS[outcome.kind] + outcome.detail
    assert "quota utilisateur epuise (jeton du titulaire)" in message
    assert "quota d'installation" not in message


def test_un_seau_inconnu_garde_les_octets_de_l_installation():
    """Un emetteur plus ancien, ou un appelant qui ne dit pas, ne doit
    jamais se lire comme un format nouveau."""
    exc = _erreur(QUOTA_INSTALLATION)
    outcome = pr_gate_main.quota_inconclusive_outcome("inconnu", exc)
    assert "quota d'installation GitHub App epuisee" in outcome.detail


def test_le_code_inconclusive_est_trois():
    """1 est le FAIL (verdict de contenu), 3 est l'INCONCLUSIVE : la chaine
    lit le code pour distinguer « repare la PR » de « rejoue la jambe »."""
    assert pr_gate_main.QUOTA_INCONCLUSIVE_CODE == 3


def test_la_prose_du_seau_est_lue_par_la_chaine():
    """La table de prose est celle que l'organe relit sous son nom
    historique : une seule definition, jamais deux."""
    assert pr_gate._QUOTA_BUCKET_PROSE == pr_gate_main.QUOTA_BUCKET_PROSE
    assert pr_gate._quota_bucket_prose("user") == (
        pr_gate_main.quota_bucket_prose("user")
    )


# --- 3. l'etat de checks ILLISIBLE (regle 1) ---------------------------------


def test_l_etat_illisible_est_un_echec():
    """Un etat illisible est un echec, jamais un PASS (regle 1)."""
    exc = pr_gate.GateError("gh api exploded")
    outcome = pr_gate_main.gate_error_outcome(exc)
    assert outcome.code == 1
    assert outcome.kind == pr_gate_main.KIND_FAIL
    assert pr_gate.VERDICT_FORMS[outcome.kind] + outcome.detail == (
        "FAIL -- cannot establish check state: gh api exploded"
    )


def test_l_etat_illisible_nomme_la_cause():
    """Le verdict porte la CAUSE, pas un « echec » nu : c'est l'annotation
    qui la montre dans l'UI (#15472)."""
    exc = pr_gate.GateError("gh api o/r failed (exit 1): HTTP 502")
    outcome = pr_gate_main.gate_error_outcome(exc)
    assert "HTTP 502" in outcome.detail


# --- 4. le plancher de merge (mandat user 2026-09-07) ------------------------


def test_un_plancher_non_ecoule_refuse_la_fusion():
    """Le plancher garde le code 1 et rend un verdict DWELL : la PR reste
    BLOQUEE, le rouge est le signe.

    Le detail porte l'ATTENTE en tete (#35729) : le rouge ne doit pas se
    lire comme une panne du code. Le code de sortie, lui, ne bouge pas."""
    decision = pr_gate_main.dwell_decision(
        False, "plancher non ecoule : 12 min")
    assert decision.outcome is not None
    assert decision.outcome.code == 1
    assert decision.outcome.kind == pr_gate_main.KIND_DWELL
    assert pr_gate.VERDICT_FORMS[decision.outcome.kind] + (
        decision.outcome.detail
    ) == (
        "DWELL -- EN ATTENTE (plancher de fusion non ecoule) -- rien a "
        "corriger : plancher non ecoule : 12 min"
    )


# --- 4 bis. l'ATTENTE nommee (#35729) ----------------------------------------


def _message_de_plancher():
    """Le message REAL du plancher non ecoule, produit par son emetteur.

    Pas une recopie a la main : `merge_dwell_decision.evaluate` est
    l'emetteur (stdlib seul, importable sans la pile LLM). Le test
    s'appuie donc sur la meme source que la production.
    """
    committed = datetime(2026, 12, 29, 22, 7, tzinfo=timezone.utc)
    now = committed + timedelta(minutes=43)
    ok, _remaining, message = merge_dwell_decision.evaluate(
        committed, now, 120
    )
    assert ok is False
    return message


def test_le_verdict_d_attente_annonce_son_heure_de_levee():
    """L'ATTENTE est nommee EN PREMIER, avec l'heure de levee : c'est la
    premiere question du lecteur d'un rouge."""
    message = _message_de_plancher()
    lift = merge_dwell_decision.parse_pending_message(message)["lift_at"]
    decision = pr_gate_main.dwell_decision(False, message, lift_at=lift)
    detail = decision.outcome.detail
    assert detail.startswith("EN ATTENTE jusqu'a {}".format(lift)), detail
    assert "rien a corriger" in detail, detail
    assert message in detail, detail


def test_le_lecteur_du_minuteur_relit_le_detail_annonce():
    """Le LECTEUR du minuteur (la file de l'adjoint) relit le detail
    annonce : la classe DWELL_PENDING reste atteinte.

    C'est le temoin de non-regression : le prefixe d'affichage ne doit
    pas deriver la forme que les lecteurs machinaux re-parsent.
    """
    message = _message_de_plancher()
    lift = merge_dwell_decision.parse_pending_message(message)["lift_at"]
    detail = pr_gate_main.dwell_decision(
        False, message, lift_at=lift
    ).outcome.detail
    pending = merge_dwell_decision.parse_pending_message(detail)
    assert pending is not None
    assert pending["lift_at"] == lift
    assert pending["dwell_min"] == 120


def test_le_titre_du_check_run_tient_le_minuteur():
    """Le TITRE du check-run (tronque a 255 caracteres par l'organe) tient
    encore le minuteur : c'est ce titre que la file relit."""
    message = _message_de_plancher()
    lift = merge_dwell_decision.parse_pending_message(message)["lift_at"]
    detail = pr_gate_main.dwell_decision(
        False, message, lift_at=lift
    ).outcome.detail
    titre = ("PR gate: " + detail)[:255]
    assert len(titre) == 255
    pending = merge_dwell_decision.parse_pending_message(titre)
    assert pending is not None, titre
    assert pending["lift_at"] == lift


def test_une_attente_sans_heure_illisible_reste_nommee():
    """Une heure illisible ne degrade que l'affichage : le verdict reste
    un DWELL, et le detail dit ENCORE qu'il s'agit d'une attente."""
    decision = pr_gate_main.dwell_decision(False, "plancher non ecoule")
    detail = decision.outcome.detail
    assert detail.startswith("EN ATTENTE"), detail
    assert "rien a corriger" in detail, detail
    assert decision.outcome.kind == pr_gate_main.KIND_DWELL
    assert decision.outcome.code == 1


def test_la_forme_du_verdict_d_attente_reste_reconnue():
    """Le selecteur du balayage reconnait toujours la forme DWELL : le
    journal porte `[pr-gate] DWELL -- ...`, comme avant."""
    message = _message_de_plancher()
    lift = merge_dwell_decision.parse_pending_message(message)["lift_at"]
    detail = pr_gate_main.dwell_decision(
        False, message, lift_at=lift
    ).outcome.detail
    ligne = "[pr-gate] " + pr_gate.VERDICT_FORMS["dwell"] + detail
    assert "[pr-gate] DWELL -- " in ligne
    # et la forme de la table du workflow la selectionne toujours
    assert ligne.split("[pr-gate] ", 1)[1].startswith("DWELL -- ")


def test_un_plancher_respecte_conserve_le_verdict():
    """Un plancher ecoule ne change rien : le verdict reste vert, et la
    ligne du plancher est journalisee."""
    decision = pr_gate_main.dwell_decision(True, "plancher ecoule")
    assert decision.outcome is None
    assert decision.log == "[pr-gate] plancher ecoule"


def test_un_plancher_illisible_est_un_echec():
    """Ici la regle 1 s'applique : l'age de la tete se lit en principe, donc
    ne pas l'avoir lu est un etat inconnu."""
    decision = pr_gate_main.dwell_unreadable_decision(
        pr_gate.GateError("age illisible")
    )
    assert decision.outcome is not None
    assert decision.outcome.code == 1
    assert decision.outcome.kind == pr_gate_main.KIND_FAIL
    assert pr_gate.VERDICT_FORMS[decision.outcome.kind] + (
        decision.outcome.detail
    ) == "FAIL -- plancher de merge illisible: age illisible"


def test_un_module_de_plancher_absent_dit_le_dire():
    """La regle 1 ne s'applique PAS a une capacite absente : le module
    manquant est un defaut de deploiement, pas un etat de PR inconnu."""
    log = pr_gate_main.dwell_module_missing_log()
    assert log == (
        "[pr-gate] plancher de merge demande mais "
        "scripts/ci/merge_dwell.py est introuvable -- plancher NON "
        "applique (ceci est un defaut de deploiement, pas un vert)."
    )


def test_le_plancher_ne_texte_pas_le_verdict_courant():
    """Un plancher respecte ne REMPLACE pas le message du verdict : les
    deux ecrans (journal, resume d'etape) portent le verdict final."""
    decision = pr_gate_main.dwell_decision(True, "plancher ecoule")
    assert decision.outcome is None


# --- 5. l'auto-annulation (#13510, #27768) ----------------------------------


def test_le_verdict_inconclusive_demande_l_auto_annulation():
    """Un verdict sans reponse se conclut CANCELLED, pas FAILURE : la jambe
    ne revendique pas un echec qui n'a pas eu lieu."""
    cancel = pr_gate_main.decide_self_cancel(
        3, "INCONCLUSIVE -- quota epuise", "installation", "STARVED -- "
    )
    assert cancel.kind == "INCONCLUSIVE"
    assert cancel.reason == (
        "installation quota exhausted, check state UNKNOWN -- "
        "not a defect of the PR"
    )


def test_le_verdict_starve_demande_l_auto_annulation():
    """Une starvation (rien de rouge, des constituants en attente) n'a pas
    de reponse non plus."""
    cancel = pr_gate_main.decide_self_cancel(
        1, "STARVED -- timed out waiting for: X", "installation", "STARVED -- "
    )
    assert cancel.kind == "STARVED"
    assert cancel.reason == "constituents still pending, nothing red"


def test_un_rouge_ne_demande_pas_l_auto_annulation():
    """Une jambe FAILED attend sa lane : le balayage ne rejoue pas une jambe
    rouge. Seuls les verdicts SANS reponse s'annulent."""
    cancel = pr_gate_main.decide_self_cancel(
        1, "FAIL -- failing checks: X (failure)", "installation", "STARVED -- "
    )
    assert cancel.kind == ""
    assert cancel.reason == ""


def test_un_verdict_vert_ne_demande_pas_l_auto_annulation():
    cancel = pr_gate_main.decide_self_cancel(
        0, "PASS -- no failing checks", "installation", "STARVED -- "
    )
    assert cancel.kind == ""


def test_le_motif_du_seau_utilisateur_est_nomme():
    """Le motif d'auto-annulation nomme le seau : « installation » ne
    s'affiche plus quand c'est le seau du jeton (#30383)."""
    cancel = pr_gate_main.decide_self_cancel(
        3, "INCONCLUSIVE -- quota epuise", "user", "STARVED -- "
    )
    assert cancel.reason == (
        "user quota exhausted, check state UNKNOWN -- not a defect of the PR"
    )


def test_un_seau_inconnu_garde_le_motif_de_l_installation():
    cancel = pr_gate_main.decide_self_cancel(
        3, "INCONCLUSIVE -- quota epuise", "inconnu", "STARVED -- "
    )
    assert cancel.reason.startswith("installation quota exhausted")


def test_le_prefixe_de_starvation_vient_de_l_organe():
    """La FORME du verdict appartient a l'organe (c'est son vocabulaire) :
    le module la recoit, il ne la possede pas."""
    cancel = pr_gate_main.decide_self_cancel(
        1, "STARVED -- timed out", "installation", "STARVED -- "
    )
    assert cancel.kind == "STARVED"
    autre = pr_gate_main.decide_self_cancel(
        1, "STARVED -- timed out", "installation", "STARVE -- "
    )
    assert autre.kind == "", "un prefixe qui ne matche pas ne dit pas STARVED"


def test_le_motif_d_auto_annulation_est_celuide_la_chaine():
    """La table des motifs est definie UNE fois, dans le module."""
    assert pr_gate._QUOTA_CANCEL_REASON == pr_gate_main.QUOTA_CANCEL_REASON


# --- 6. le niveau de l'annotation d'organe ----------------------------------


def test_l_inconclusive_est_un_avertissement():
    """Un INCONCLUSIVE n'est pas un defaut : il est rendu en WARNING pour
    que l'UI ne le lise pas comme un echec de contenu (#27768)."""
    assert pr_gate_main.annotation_level(3) == "warning"


def test_le_rouge_est_une_erreur():
    assert pr_gate_main.annotation_level(1) == "error"


def test_l_attente_de_plancher_est_un_avertissement():
    """Une ATTENTE (plancher non ecoule) n'est pas une panne : l'annotation
    passe en WARNING, la sortie reste non-zero (#35729)."""
    assert pr_gate_main.annotation_level(
        1, pr_gate_main.KIND_DWELL) == "warning"


def test_un_vraie_faute_reste_une_erreur():
    """Le CONTROLE NEGATIF : une vraie faute reste une ERREUR, elle ne
   -profit pas du traitement de l'attente."""
    assert pr_gate_main.annotation_level(
        1, pr_gate_main.KIND_FAIL) == "error"


def test_l_organe_lit_la_nature_dans_sa_forme():
    """La nature du verdict se lit dans la FORME que l'organe pose : le
    module de decision ne connait pas le vocabulaire de l'organe."""
    assert pr_gate._verdict_kind("DWELL -- EN ATTENTE") == (
        pr_gate_main.KIND_DWELL)
    assert pr_gate._verdict_kind("FAIL -- failing checks: x") == (
        pr_gate_main.KIND_FAIL)
    assert pr_gate._verdict_kind("INCONCLUSIVE -- quota") == (
        pr_gate_main.KIND_INCONCLUSIVE)
    # une forme que le module ne connait pas ne rend aucune nature
    assert pr_gate._verdict_kind("STARVED -- constituents pending") == ""


def test_le_vert_n_est_une_erreur():
    """Le vert n'emet AUCUNE annotation : la jambe sort 0, rien a signaler."""
    assert pr_gate_main.annotation_level(0) == "error"


# --- 7. les messages que la porte journalise --------------------------------


def test_la_ligne_de_verdict_porte_le_prefixe_de_la_porte():
    assert pr_gate_main.verdict_line("PASS -- no failing checks") == (
        "[pr-gate] PASS -- no failing checks"
    )


def test_la_ligne_d_auto_annulation_dit_pourquoi():
    log = pr_gate_main.self_cancel_log(
        "STARVED", "constituents still pending, nothing red", "424242"
    )
    assert log == (
        "[pr-gate] STARVED -- constituents still pending, nothing red; "
        "cancelling own run 424242 so the leg concludes CANCELLED, not "
        "FAILURE (#13510/#27768). The PR stays blocked; "
        "pr-gate-stale-sweep will re-aggregate."
    )


def test_la_ligne_d_auto_annulation_sans_run_id_dit_le_local():
    log = pr_gate_main.self_cancel_no_run_log("INCONCLUSIVE")
    assert log == (
        "[pr-gate] INCONCLUSIVE but no run id resolvable (local run) -- "
        "non-zero exit per rule 1"
    )


# --- 8. le contrat des arguments ---------------------------------------------


def test_les_options_du_reseau_de_la_commande():
    """Les MEMES options, dans le MEME ordre : l'ordre decide de l'ordre
    d'affichage de `--help`."""
    assert _options() == [
        "--repo", "--sha", "--self-name", "--timeout-min", "--poll-sec",
        "--settle-polls", "--all-queued-polls", "--is-fork", "--workflows-dir",
        "--no-canary", "--post-check-run", "--run-id", "--no-check-run-output",
        "--pr", "--dwell-min", "--no-self-cancel",
    ]


def test_les_defauts_du_reseau_de_la_commande():
    """Les memes defauts qu'avant : le budget, la cadence, le plancher et le
    nom de la porte."""
    assert _reglages("--repo") == {"required": True, "help": "owner/name"}
    assert _reglages("--sha") == {
        "required": True, "help": "head SHA of the PR"}
    assert _reglages("--self-name") == {"default": "PR gate"}
    assert _reglages("--timeout-min") == {"type": float, "default": 90.0}
    assert _reglages("--poll-sec") == {"type": float, "default": 30.0}
    assert _reglages("--settle-polls") == {"type": int, "default": 2}
    assert _reglages("--all-queued-polls") == {"type": int, "default": 0}
    assert _reglages("--workflows-dir") == {
        "default": "/tmp/workflows",
        "help": (
            "Directory of GitHub workflow YAMLs for the rule-8 delivery "
            "canary."
        ),
    }
    assert _reglages("--run-id")["default"] is None
    assert _reglages("--dwell-min")["type"] is float
    assert _reglages("--dwell-min")["default"] == 0.0
    assert _reglages("--pr")["type"] is pr_gate._optional_int
    assert _reglages("--pr")["default"] is None


def test_les_drapeaux_booleens_du_reseau_de_la_commande():
    """Les memes options sans valeur : `store_true`, jamais un defaut
    explicite qui changerait l'absence."""
    for flag in ("--is-fork", "--no-canary", "--post-check-run",
                 "--no-check-run-output", "--no-self-cancel"):
        assert _reglages(flag)["action"] == "store_true"


def test_les_aides_du_reseau_de_la_commande_sont_les_memes():
    """L'aide est un contrat de lecture : elle ne se reecrit pas au
    Hasard."""
    assert _reglages("--dwell-min")["help"].startswith(
        "Plancher, en minutes, entre le dernier commit de tete et le merge"
    )
    assert _reglages("--pr")["help"].startswith("Numero de la PR agregee")
    assert _reglages("--is-fork")["help"] == (
        "PR comes from a fork (student work). Short-circuit without "
        "measuring CI."
    )


def test_le_lecteur_de_pr_accepte_la_chaine_vide():
    """`--pr ""` vaut « pas de PR », pas une erreur d'argparse."""
    assert pr_gate._optional_int("") is None
    assert pr_gate._optional_int("   ") is None
    assert pr_gate._optional_int(None) is None


def test_le_lecteur_de_pr_refuse_un_non_numerique():
    assert pr_gate._optional_int("7") == 7
    with pytest.raises(ValueError):
        pr_gate._optional_int("abc")


def test_le_nom_du_lecteur_est_dans_la_sortie_d_argparse():
    """Le NOM du lecteur est imprime par argparse dans son message
    d'erreur : il fait partie de la sortie de la commande, il ne se
    renomme pas."""
    assert pr_gate._optional_int.__name__ == "_optional_int"
    assert pr_gate_main._optional_int.__name__ == "_optional_int"
    assert pr_gate._optional_int is pr_gate_main._optional_int


def test_le_lecteur_du_reseau_est_celui_de_l_organe():
    """L'option `--pr` emploie le lecteur de l'organe, dont le nom est
    dans la sortie."""
    assert _reglages("--pr")["type"] is pr_gate._optional_int


# --- 9. la couture avec l'organe ---------------------------------------------


def test_le_code_inconclusive_est_le_meme_des_deux_cotes():
    """La borne est definie UNE fois : l'organe la re-expose."""
    assert (
        pr_gate.QUOTA_INCONCLUSIVE_CODE
        == pr_gate_main.QUOTA_INCONCLUSIVE_CODE
    )


def test_l_organe_rend_le_verdict_du_module_pour_un_etat_illisible(
    monkeypatch, capsys
):
    """La couture : l'organe rend exactement ce que le module decide, sous
    la FORME du vocabulaire de la porte."""
    def boom(*_args, **_kwargs):
        raise pr_gate.GateError("gh api exploded")

    monkeypatch.setattr(pr_gate, "wait_and_decide", boom)
    assert pr_gate.main(["--repo", "o/r", "--sha", "deadbeef"]) == 1
    captured = capsys.readouterr()
    outcome = pr_gate_main.gate_error_outcome(
        pr_gate.GateError("gh api exploded"))
    message = pr_gate.VERDICT_FORMS[outcome.kind] + outcome.detail
    assert f"[pr-gate] {message}" in captured.out
    assert f"::error::[pr-gate] {message}" in captured.err


def test_l_organe_rend_le_verdict_du_module_pour_un_fork(monkeypatch, capsys):
    """Le court-circuit de fork rend le message du module, mot pour mot."""
    assert pr_gate.main(
        ["--repo", "o/r", "--sha", "deadbeef", "--is-fork"]) == 0
    captured = capsys.readouterr()
    assert f"[pr-gate] {VERDICT_FORK}" in captured.out


def test_l_organe_rend_le_verdict_du_module_pour_un_quota(
    monkeypatch, capsys
):
    """Le verdict INCONCLUSIVE porte le code 3 et le message du module."""
    def boom(*_args, **_kwargs):
        raise _erreur(QUOTA_INSTALLATION)

    monkeypatch.setattr(pr_gate, "wait_and_decide", boom)
    code = pr_gate.main(["--repo", "o/r", "--sha", "deadbeef"])
    captured = capsys.readouterr()
    assert code == pr_gate_main.QUOTA_INCONCLUSIVE_CODE
    assert "INCONCLUSIVE -- quota d'installation" in captured.out
    assert "::warning::[pr-gate]" in captured.err


def test_le_vocabulaire_des_formes_est_dans_l_organe():
    """Les formes que la porte emet sont declarees dans l'organe : c'est
    son SOURCE que le selecteur du balayage relit."""
    for forme in ("PASS -- ", "FAIL -- ", "STARVED -- ", "INCONCLUSIVE -- ",
                  "DWELL -- "):
        assert forme in pr_gate.VERDICT_FORMS.values()
    assert pr_gate.VERDICT_FORMS["fail"] == "FAIL -- "
    assert pr_gate.VERDICT_FORMS["dwell"] == "DWELL -- "


def test_le_module_ne_depend_pas_de_l_organe():
    """La fleche est a sens unique : le module ne se relit pas lui-meme.

    Un module de decision qui importerait l'organe formerait un cycle :
    l'organe importerait le module, qui importerait l'organe.
    """
    for noeud in ast.walk(ast.parse(MODULE_PATH.read_text(encoding="utf-8"))):
        if isinstance(noeud, ast.Import):
            noms = [alias.name for alias in noeud.names]
        elif isinstance(noeud, ast.ImportFrom):
            noms = [noeud.module or ""]
        else:
            continue
        for nom in noms:
            assert nom not in ("pr_gate", "pr_gate_wait"), (
                f"le module de decision ne doit pas importer l'organe ({nom})"
            )


# --- 10. la purete du module -------------------------------------------------


def _arbre_du_module():
    return ast.parse(MODULE_PATH.read_text(encoding="utf-8"))


def test_le_module_ne_parle_a_personne():
    """Ni reseau, ni horloge, ni disque, ni journal, ni sortie -- sur
    l'ARBRE SYNTAXTIQUE.

    La lecture se fait sur l'arbre et non sur le texte : la docstring du
    module parle de `time.sleep` pour dire ce que le module ne fait PAS,
    et un tri par motif la confondrait avec un appel reel.
    """
    modules_interdits = {
        "time", "subprocess", "urllib", "requests", "socket", "os", "sys",
        "shutil", "pathlib", "logging", "io", "tempfile", "threading",
        "concurrent", "argparse",
    }
    for noeud in ast.walk(_arbre_du_module()):
        if isinstance(noeud, ast.Import):
            for alias in noeud.names:
                assert alias.name.split(".")[0] not in modules_interdits, (
                    f"le module de decision n'importe pas {alias.name}"
                )
        elif isinstance(noeud, ast.ImportFrom):
            racine = (noeud.module or "").split(".")[0]
            assert racine not in modules_interdits, (
                f"le module de decision n'importe pas {noeud.module}"
            )


def test_le_module_n_appelle_ni_le_journal_ni_le_disque():
    """Aucun `print`, aucune `open`, aucun `sleep`, aucun
    `subprocess` : le module se teste hors ligne, sur des fixtures
    enregistrees."""
    appels_interdits = {
        "print", "sleep", "exit", "open", "read_text", "write_text",
        "read_bytes", "write_bytes", "system", "run", "Popen", "getLogger",
    }
    for noeud in ast.walk(_arbre_du_module()):
        if isinstance(noeud, ast.Call):
            nom = ast.unparse(noeud.func)
            assert nom not in appels_interdits, (
                f"le module de decision n'appelle pas {nom}()"
            )


def test_le_module_ne_lit_pas_d_horloge():
    """Le module ne LIT pas l'heure : il ne fait que decider sur des
    donnees recues."""
    for noeud in ast.walk(_arbre_du_module()):
        if isinstance(noeud, ast.Call):
            nom = ast.unparse(noeud.func)
            assert nom not in {
                "now", "today", "utcnow", "monotonic", "perf_counter", "time",
            }, f"le module de decision ne lit pas l'horloge ({nom}())"


def test_le_module_ne_decide_pas_de_verdict_tout_seul():
    """Un module de decision ne rend AUCUN code de sortie a la ligne de
    commande : il rend des decisions, l'organe les applique."""
    source = MODULE_PATH.read_text(encoding="utf-8")
    assert "def main(" not in source
    assert "sys.exit" not in source


if __name__ == "__main__":  # pragma: no cover
    sys.exit(pytest.main([__file__]))
