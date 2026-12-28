#!/usr/bin/env python3
"""Temoin de la COUCHE DES CAUSES du detecteur de `PR gate` absent (#32688).

`scripts/ci/pr_gate_missing_causes.py` est une couche **pure** : elle lit les
mesures nommees par le contrat du driver et rend `(cause, detail)` -- aucun
reseau, aucune horloge, aucun disque. Le module annonce lui-meme etre « testee
seule », et son remede `unknown` pretend que « la forme du detail est
garantie par `prescribe()` et verifiee par les tests » : aucun fichier de
temoin n'existait pour cette couche. Ce fichier le comble.

Ce que le temoin epingle :

- la taxonomie des causes et son **ORDRE** impose par #14477 (le dirty
  domine : il supprime tout run `pull_request`, meme apres re-poussee) ;
- la cause `skip_ci` reconnue dans le **corps** du message de tete, pas
  seulement dans le sujet (mesure du 2026-12-17, PR #32498) ;
- l'orthographe du login du bot lue par un point de comparaison UNIQUE
  (cause `bot`, multi-orthographe #15758) ;
- le `detail` de la cause `unknown` : il nomme les mesures faites ;
- le remede de chaque cause, et le fait que le remede `unknown` re-expose
  les valeurs mesurees.
"""

import os
import sys

sys.path.insert(0, os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), "ci"))

from pr_gate_missing_causes import (  # noqa: E402
    head_body,
    head_message,
    head_subject,
    is_bot_author,
    prescribe,
    remediation_for,
)


def _pr(**champs):
    """Mesures minimales du driver ; les absentes valent `None`."""
    base = {
        "mergeable_state": None,
        "base_changed_at": None,
        "last_pr_run_at": None,
        "head_subject": "",
        "head_body": "",
        "author_login": "jsboige",
    }
    base.update(champs)
    return base


# --- Taxonomie et ORDRE des causes -------------------------------------


def test_le_conflit_domme_la_cause_conflict():
    cause, detail = prescribe(_pr(mergeable_state="dirty"))
    assert cause == "conflict"
    assert "mergeable_state=dirty" in detail


def test_le_conflit_domeine_toutes_les_autres_causes():
    """#14477 : le dirty supprime TOUT run `pull_request` -- il domine."""
    cause, _ = prescribe(_pr(
        mergeable_state="dirty",
        base_changed_at="2026-12-20T10:00:00Z",
        last_pr_run_at=None,
        head_subject="chore: rien [skip ci]",
        author_login="github-actions[bot]",
    ))
    assert cause == "conflict"


def test_le_retarget_exige_un_base_ref_changed_posterieur_au_dernier_run():
    cause, detail = prescribe(_pr(
        mergeable_state="clean",
        base_changed_at="2026-12-20T10:00:00Z",
        last_pr_run_at="2026-12-20T09:00:00Z",
    ))
    assert cause == "retarget"
    assert "base_ref_changed=2026-12-20T10:00:00Z" in detail


def test_un_base_ref_changed_anterieur_au_dernier_run_n_est_pas_un_retarget():
    cause, _ = prescribe(_pr(
        mergeable_state="clean",
        base_changed_at="2026-12-20T08:00:00Z",
        last_pr_run_at="2026-12-20T09:00:00Z",
    ))
    assert cause == "unknown"


def test_le_marqueur_de_saut_de_ci_dans_le_SUJET_est_nomme():
    cause, detail = prescribe(_pr(head_subject="chore: rien [skip ci]"))
    assert cause == "skip_ci"
    assert "sujet" in detail


def test_le_marqueur_de_saut_de_ci_dans_le_CORPS_est_nomme():
    """#32688 : le marqueur cite en clair dans le corps eteint les runs."""
    cause, detail = prescribe(_pr(
        head_subject="chore: une ligne propre",
        head_body="le texte du corps porte [skip ci] en clair",
    ))
    assert cause == "skip_ci"
    assert "corps" in detail


def test_le_marqueur_de_saut_de_ci_est_reconnu_sans_egard_a_la_casse():
    cause, _ = prescribe(_pr(head_subject="chore: rien [SKIP CI]"))
    assert cause == "skip_ci"


def test_un_auteur_bot_sans_autre_signal_donne_la_cause_bot():
    cause, detail = prescribe(_pr(author_login="github-actions[bot]"))
    assert cause == "bot"
    assert "github-actions[bot]" in detail


def test_une_auteur_humain_sans_autre_signal_donne_la_cause_inconnue():
    cause, detail = prescribe(_pr(mergeable_state="clean",
                                    author_login="jsboige"))
    assert cause == "unknown"
    assert "mergeable_state=clean" in detail
    assert "auteur jsboige" in detail


def test_le_remarqueur_de_saut_de_ci_prime_sur_le_bot():
    """L'ordre est impose : le marqueur de saut de CI est nomme avant le bot."""
    cause, _ = prescribe(_pr(head_subject="chore: rien [skip ci]",
                             author_login="github-actions[bot]"))
    assert cause == "skip_ci"


# --- Point de comparaison UNIQUE de l'orthographe du bot ---------------


def test_le_login_du_bot_est_reconnu_quelle_que_soit_son_orthographe():
    assert is_bot_author("github-actions[bot]")
    assert is_bot_author("app/github-actions")
    assert is_bot_author("github-actions")
    assert not is_bot_author("jsboige")
    assert not is_bot_author("github-actions-malicious")
    assert not is_bot_author(None)
    assert not is_bot_author("")


# --- Le message de tete : sujet + corps ---------------------------------


def test_le_message_de_tete_concatene_sujet_et_corps():
    pr = _pr(head_subject="sujet", head_body="corps")
    assert head_subject(pr) == "sujet"
    assert head_body(pr) == "corps"
    assert head_message(pr) == "sujet\ncorps"


def test_un_message_sans_corps_rend_le_seul_sujet():
    assert head_message(_pr(head_subject="sujet")) == "sujet"


# --- Remedes ------------------------------------------------------------


def test_le_remede_de_chaque_cause_est_non_vide():
    for cause in ("conflict", "retarget", "skip_ci", "bot"):
        assert remediation_for(cause, "detail").strip()


def test_le_remede_inconnu_reexpose_les_valeurs_mesurees():
    cause, detail = prescribe(_pr(mergeable_state="behind",
                                    author_login="mcode-cloud-159"))
    assert cause == "unknown"
    remede = remediation_for(cause, detail)
    assert "behind" in remede
    assert "mcode-cloud-159" in remede
