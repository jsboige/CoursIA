"""Controles du banc A16 et de son artefact exhaustif."""

import json
from pathlib import Path

from ict import whitehead_a16_ordre as study
from ict import whitehead_calibrated_null as calibration
from ict import whitehead_extensive_connection as wec


def test_inverse_est_une_involution():
    for mask in range(1 << 10):
        assert study.reverse_mask(5, study.reverse_mask(5, mask)) == mask


def test_oracle_et_temoin_sont_invariants_sur_quatre_regions():
    for mask in range(1 << 6):
        status, witness = study.oracle(4, mask)
        reverse_status, _ = study.oracle(4, study.reverse_mask(4, mask))
        assert status == reverse_status
        assert status in {"true", "false"}
        if witness:
            relation = calibration.relation_from_mask(4, mask)
            relation.prepare()
            assert relation.dissects_mask(witness["region"], witness["membres"])
            assert relation.dissects_mask(witness["autre"], witness["membres"])
            assert witness["region"] != witness["autre"]


def test_temoin_six_regions_est_verifiable():
    mask = 1023
    reverse = study.reverse_mask(6, mask)
    assert reverse == 32664
    assert study.instrument(6, mask) == "true"
    assert study.instrument(6, reverse) == "false"
    status, witness = study.oracle(6, mask)
    assert status == "false"
    assert witness == {"region": 0, "autre": 1, "membres": 60}
    relation = calibration.relation_from_mask(6, mask)
    relation.prepare()
    assert relation.dissects_mask(0, 60)
    assert relation.dissects_mask(1, 60)


def test_oracle_signale_un_plafond_apres_un_temoin(monkeypatch):
    relation = calibration.relation_from_mask(6, 1023)
    original = relation.dissection_masks

    def capped(region, want):
        masks, state, count = original(region, want=want)
        return masks, (wec.ENUM_PLAFOND if region == 5 else state), count

    monkeypatch.setattr(relation, "dissection_masks", capped)
    monkeypatch.setattr(calibration, "relation_from_mask", lambda *_: relation)
    status, witness = study.oracle(6, 1023)
    assert status == "partiel"
    assert witness is not None


def test_oracle_inverse_partiel_est_indecis(monkeypatch):
    monkeypatch.setattr(study, "instrument", lambda *_: "true")
    monkeypatch.setattr(study, "oracle", lambda size, mask: (
        ("partiel", None) if mask == 4 else ("false", None)
    ))
    result = study.census(3)
    assert result["indecis"] == 2
    assert result["faux_negatifs"] == 6


def test_banc_reproduit_un_petit_recensement():
    result = study.census(4)
    assert result["relations"] == 64
    assert sum(result["paires_statuts"].values()) == 64
    assert result["faux_positifs"] == result["indecis"] == result["desaccords_oracle"] == 0


def test_artefact_et_partitions():
    path = Path(study.RESULTS)
    data = json.loads(path.read_text(encoding="utf-8"))
    assert len(data["recensements"]) == 2
    for result, size in zip(data["recensements"], (5, 6)):
        assert result["taille"] == size
        assert result["relations"] == 1 << (size * (size - 1) // 2)
        assert sum(result["paires_statuts"].values()) == result["relations"]
        assert result["indecis"] == result["desaccords_oracle"] == result["faux_positifs"] == 0
