"""Tests du tableau de flotte (scripts/coordination/tableau_flotte.py)."""
from __future__ import annotations

import sys
from datetime import datetime, timezone
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "coordination"))

import tableau_flotte as tf  # noqa: E402

MAINTENANT = datetime(2026, 12, 1, 20, 0, tzinfo=timezone.utc)


def _pr(num, lane=None, cree="2026-12-01T18:00:00Z", fusion=None, lignes=500, branche="feature/x"):
    body = f"Grain B/correction lane {lane}" if lane else "pas de tag"
    return {"number": num, "body": body, "createdAt": cree, "mergedAt": fusion,
            "additions": lignes, "deletions": 0, "headRefName": branche}


def test_la_lane_se_lit_dans_le_tag_grain():
    assert tf.classer(_pr(1, "myia-po-2023:CoursIA")) == "myia-po-2023:CoursIA"


def test_sans_tag_va_au_seau_sans_tag():
    assert tf.classer(_pr(1)) == tf.SANS_TAG


def test_les_bonus_sortent_par_branche_et_par_lane():
    assert tf.classer(_pr(1, "myia-po-2023:CoursIA", branche="nbcoder/auto-12")) == tf.BONUS
    assert tf.classer(_pr(2, "myia-po-2023:CoursIA", branche="wt/vibe-relay-3")) == tf.BONUS
    assert tf.classer(_pr(3, "myia-ai-01:vllm")) == tf.BONUS


def test_les_fenetres_comptent_ouvertures_et_fusions():
    prs = [
        _pr(1, "myia-po-2023:CoursIA", cree="2026-12-01T19:00:00Z", fusion="2026-12-01T19:30:00Z"),
        _pr(2, "myia-po-2023:CoursIA", cree="2026-11-30T22:00:00Z"),
        _pr(3, "myia-po-2023:CoursIA", cree="2026-11-30T10:00:00Z", fusion="2026-11-30T12:00:00Z"),
    ]
    s = tf.compter(prs, MAINTENANT)["myia-po-2023:CoursIA"]
    assert s["ouv"] == {6: 1, 24: 2, 48: 3}
    assert s["fus"] == {6: 1, 24: 1, 48: 2}
    assert s["fus4"] == 1


def test_une_pr_fine_se_compte_a_part():
    prs = [_pr(1, "myia-po-2024:CoursIA", lignes=20), _pr(2, "myia-po-2024:CoursIA", lignes=400)]
    assert tf.compter(prs, MAINTENANT)["myia-po-2024:CoursIA"]["fines24"] == 1


def test_la_file_nomme_la_lane_porteuse_sinon_libre():
    draw = {"lanes": {"myia-po-2023:CoursIA": {"queue": [{"number": 11}]}}}
    grains = [{"numero": 11, "titre": "a", "attente_jours": 90.0, "prs_ouvertes": []},
              {"numero": 12, "titre": "b|c", "attente_jours": 80.0, "prs_ouvertes": [{"n": 1}]}]
    out = tf.rendre({}, grains, tf.lanes_en_file(draw), MAINTENANT, 25, None)
    assert "| #11 | 90.0 | 0 | po-2023:CoursIA | a |" in out
    assert "| #12 | 80.0 | 1 | libre | b/c |" in out


def test_les_totaux_de_sante_excluent_les_bonus():
    prs = [_pr(1, "myia-po-2023:CoursIA"), _pr(2, branche="nbcoder/auto-1"),
           _pr(3, branche="nbcoder/auto-2")]
    out = tf.rendre(tf.compter(prs, MAINTENANT), [], {}, MAINTENANT, 25, None)
    assert "0.2 PR ouvertes/h sur 6 h" in out
    assert out.index("po-2023:CoursIA") < out.index(tf.BONUS)


def test_une_issue_hors_flotte_n_est_pas_offerte_comme_libre():
    grains = [{"numero": 24913, "titre": "x", "attente_jours": 19.0, "prs_ouvertes": []}]
    out = tf.rendre({}, grains, {}, MAINTENANT, 25, None, {24913})
    assert "| #24913 | 19.0 | 0 | hors flotte | x |" in out
