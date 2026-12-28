"""Témoins du banc S1 relu avec trois mesures (#35086).

Les trois derniers tests portent sur les données versées dans
``scripts/results/`` : la courbe publiée doit être reproduite à l'identique,
et l'agrégat des trois mesures doit se recalculer depuis ses lignes.
"""

from __future__ import annotations

import json
from pathlib import Path

import pytest

from ict.strate6_s1_adoption import s1_seed_curve
from ict.strate6_s1_trois_mesures import (
    MESURES,
    analyze,
    check_against_sweep,
    read_records,
    seed_record,
)

_RESULTS = Path(__file__).resolve().parents[5] / "scripts" / "results"
_LIGNES = _RESULTS / "strate6_s1_trois_mesures.jsonl"
_PETIT = dict(radii=(0.05, 0.25, 0.50), n_rounds=200, n_samples=6, tau=4)


@pytest.mark.parametrize("k", [2, 8])
def test_occupation_finale_reproduit_le_banc_d_origine(k: int) -> None:
    """Mêmes graines, même ordre d'appel : ``B`` est celui de ``s1_seed_curve``."""
    rec = seed_record(k, 3, **_PETIT)
    ref = s1_seed_curve(k, 3, **_PETIT)
    for name in ("anchor", "A_expH", "basins", "radii", "B"):
        assert rec[name] == ref[name], name


def test_les_trois_mesures_sont_ordonnees_dans_chaque_zone() -> None:
    rec = seed_record(4, 1, **_PETIT)
    zones = [
        (rec["B_maintien"], rec["B"], rec["B_premier_passage"]),
        *(
            tuple(z[name] for name in ("maintien", "occupation_finale", "premier_passage"))
            for z in rec["autres_zones"].values()
        ),
    ]
    assert len(zones) == 3
    for maintien, occupation, passage in zones:
        for m, o, p in zip(maintien, occupation, passage):
            assert m <= o <= p


def test_lignes_versees_egales_aux_deux_sweeps() -> None:
    records = read_records(str(_LIGNES))
    assert sorted((r["k"], r["seed"]) for r in records) == [
        (k, s) for k in (1, 2, 4, 8) for s in range(20)
    ]
    for sweep in ("strate6_s1_sweep.jsonl", "strate6_s1_consigne_scan.jsonl"):
        assert check_against_sweep(records, str(_RESULTS / sweep)) == [], sweep


def test_agregat_verse_recalcule_depuis_les_lignes() -> None:
    committed = json.loads(
        (_RESULTS / "strate6_s1_trois_mesures_aggregate.json").read_text(
            encoding="utf-8"
        )
    )
    result = analyze(str(_LIGNES), source=committed["source"])
    assert json.loads(json.dumps(result)) == committed


def test_la_mesure_publiee_est_l_occupation_finale() -> None:
    """L'agrégat publié à l'origine se relit à l'identique dans le nouveau."""
    publie = json.loads(
        (_RESULTS / "strate6_s1_aggregate.json").read_text(encoding="utf-8")
    )
    publie.pop("source")
    nouveau = analyze(str(_LIGNES))["mesures"]
    assert set(nouveau) == set(MESURES)
    assert json.loads(json.dumps(nouveau["occupation_finale"])) == publie
