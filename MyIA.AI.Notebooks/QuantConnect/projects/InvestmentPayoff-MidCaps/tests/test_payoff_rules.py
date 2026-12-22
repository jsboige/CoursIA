"""Tests des règles de l'hypothèse « investissement qui paie » (#32799), hors de LEAN."""

import math
import sys
from datetime import datetime, timedelta
from pathlib import Path

import pytest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from payoff_rules import (  # noqa: E402
    AnnualHistory,
    AnnualRecord,
    classify,
    investment_phase,
    is_capex_cut,
    is_payoff,
    is_payoff_wide,
    median,
    momentum_12_1,
    overlap,
    select_arm,
    sleeve_weights,
    top_n,
)


def rec(year, revenue=100.0, ocf=10.0, ic=100.0, dwc=0.0, capex=-5.0, debt=20.0):
    return AnnualRecord.build(datetime(year, 12, 31), revenue, ocf, ic, dwc, capex, debt)


def years(*records):
    """A0 en premier, comme `AnnualHistory.usable`."""
    return list(records)


def test_build_rejects_missing_or_non_positive_capital():
    assert AnnualRecord.build(datetime(2020, 12, 31), 100, 10, 0) is None
    assert AnnualRecord.build(datetime(2020, 12, 31), math.nan, 10, 100) is None
    assert AnnualRecord.build(datetime(2020, 12, 31), 100, None, 100) is None


def test_build_sets_missing_optional_fields_to_zero():
    r = AnnualRecord.build(datetime(2020, 12, 31), 100, 10, 50, dwc=math.nan, capex=None, debt=math.nan)
    assert (r.dwc, r.capex, r.debt) == (0.0, 0.0, 0.0)


def test_flow_yield_removes_working_capital_change():
    # Le BFR a consommé 4 : le flux opérationnel publié vaut 6, le flux hors BFR 10.
    r = rec(2020, ocf=6.0, dwc=-4.0, ic=50.0)
    assert r.flow_yield == pytest.approx(10.0 / 50.0)


def test_intensity_uses_absolute_capex():
    assert rec(2020, capex=-30.0, ic=100.0).intensity == pytest.approx(0.30)


def test_payoff_requires_two_rising_years_without_more_debt():
    good = years(rec(2023, revenue=130, ocf=16), rec(2022, revenue=115, ocf=13),
                 rec(2021, revenue=100, ocf=10), rec(2020))
    assert is_payoff(good)
    flat_sales = years(rec(2023, revenue=130, ocf=16), rec(2022, revenue=100, ocf=13),
                       rec(2021, revenue=100, ocf=10), rec(2020))
    assert not is_payoff(flat_sales)
    more_debt = years(rec(2023, revenue=130, ocf=16, debt=40), rec(2022, revenue=115, ocf=13),
                      rec(2021, revenue=100, ocf=10, debt=20), rec(2020))
    assert not is_payoff(more_debt)


def test_capex_cut_control():
    # Le flux libre monte parce que l'investissement baisse, le flux hors BFR ne monte pas.
    cut = years(rec(2023, ocf=10, capex=-2), rec(2022, ocf=10, capex=-6),
                rec(2021, ocf=10, capex=-10), rec(2020))
    assert is_capex_cut(cut)
    real_gain = years(rec(2023, ocf=15, capex=-2), rec(2022), rec(2021, ocf=10, capex=-10), rec(2020))
    assert not is_capex_cut(real_gain)


def test_investment_phase_is_mean_of_a3_and_a2():
    ys = years(rec(2023), rec(2022), rec(2021, capex=-20), rec(2020, capex=-40))
    assert investment_phase(ys) == pytest.approx(0.30)


def test_classify_splits_heavy_investors_into_signal_and_heavy():
    payoff = years(rec(2023, revenue=130, ocf=16), rec(2022, revenue=115, ocf=13),
                   rec(2021, revenue=100, ocf=10, capex=-30), rec(2020, capex=-30))
    # Investissement maintenu : ni signal, ni contrôle.
    no_payoff = years(rec(2023, revenue=90, capex=-30), rec(2022, revenue=95, capex=-30),
                      rec(2021, revenue=100, capex=-30), rec(2020, capex=-30))
    # Un titre du signal appartient aussi au bras élargi (suite 4, #32901).
    assert classify(payoff, 0.10) == {"peers", "signal", "wide"}
    assert classify(no_payoff, 0.10) == {"peers", "heavy"}
    # Sous la médiane, ni signal ni lourd, même avec des ventes en hausse.
    assert classify(payoff, 0.50) == {"peers"}


def test_median():
    assert median([3, 1, 2]) == 2
    assert median([4, 1, 2, 3]) == 2.5
    assert math.isnan(median([]))


def test_select_arm_uses_median_of_the_same_candidates():
    light = years(rec(2023), rec(2022), rec(2021, capex=-5), rec(2020, capex=-5))
    payoff = years(rec(2023, revenue=130, ocf=16), rec(2022, revenue=115, ocf=13),
                   rec(2021, revenue=100, ocf=10, capex=-30), rec(2020, capex=-30))
    stalled = years(rec(2023, revenue=90, capex=-40), rec(2022, revenue=95, capex=-40),
                    rec(2021, revenue=100, capex=-40), rec(2020, capex=-40))
    # Médiane de la phase d'investissement sur A, B, C, D : (0,05 + 0,30) / 2.
    candidates = {"A": light, "B": payoff, "C": stalled, "D": light}
    assert select_arm(candidates, "peers") == ["A", "B", "C", "D"]
    assert select_arm(candidates, "signal") == ["B"]
    assert select_arm(candidates, "heavy") == ["C"]
    assert select_arm(candidates, "wide") == ["B"]
    with pytest.raises(ValueError):
        select_arm(candidates, "autre")
    # Les jumeaux factoriels se classent par score dans main.py, pas par select_arm.
    with pytest.raises(ValueError):
        select_arm(candidates, "value")


def test_wide_drops_only_the_middle_year():
    # A1 sous A2 pour les ventes et le flux : hors du signal, dans le bras élargi.
    dip = years(rec(2023, revenue=130, ocf=16), rec(2022, revenue=95, ocf=8),
                rec(2021, revenue=100, ocf=10, capex=-30), rec(2020, capex=-30))
    assert not is_payoff(dip)
    assert is_payoff_wide(dip)
    assert classify(dip, 0.10) == {"peers", "heavy", "wide"}
    # Le levier reste exigé : plus de dette en A0 qu'en A2, hors du bras élargi.
    dip_debt = years(rec(2023, revenue=130, ocf=16, debt=40), rec(2022, revenue=95, ocf=8),
                     rec(2021, revenue=100, ocf=10, debt=20), rec(2020))
    assert not is_payoff_wide(dip_debt)
    # Ventes en hausse mais flux plus bas qu'en A2 : hors du bras élargi.
    flow_down = years(rec(2023, revenue=130, ocf=9), rec(2022, revenue=115, ocf=13),
                      rec(2021, revenue=100, ocf=10), rec(2020))
    assert not is_payoff_wide(flow_down)
    # La phase d'investissement reste exigée : sous la médiane, pas de bras élargi.
    assert "wide" not in classify(dip, 0.50)


def test_momentum_12_1_skips_the_last_month():
    # 252 clôtures : la plus ancienne vaut 50, celle de 21 séances avant la fin vaut 60.
    closes = [50.0] + [55.0] * 230 + [60.0] + [80.0] * 20
    assert len(closes) == 252
    assert momentum_12_1(closes) == pytest.approx(60.0 / 50.0 - 1.0)
    # Le dernier mois (80) n'entre pas dans la mesure.
    assert momentum_12_1(closes[:-1] + [500.0]) == pytest.approx(0.2)


def test_momentum_12_1_needs_a_full_year_of_positive_prices():
    assert momentum_12_1([10.0] * 251) is None
    assert momentum_12_1([0.0] + [10.0] * 251) is None
    assert momentum_12_1([10.0] * 231 + [math.nan] + [10.0] * 20) is None


def test_top_n_ranks_by_score_then_key_and_skips_unclassable():
    scores = {"A": 0.10, "B": 0.30, "C": None, "D": math.nan, "E": 0.30, "F": -0.05}
    # B et E à égalité : départage par clé.
    assert top_n(scores, 2) == ["B", "E"]
    assert top_n(scores, 10) == ["B", "E", "A", "F"]
    # Rendement du flux libre : une valeur négative ou nulle n'est pas classée.
    assert top_n(scores, 10, positive_only=True) == ["B", "E", "A"]
    assert top_n(scores, 0) == []


def test_overlap_is_share_of_signal_found_in_twin():
    assert overlap(["A", "B", "C", "D"], ["B", "D", "X"]) == pytest.approx(0.5)
    assert overlap(["A"], []) == 0.0
    assert overlap([], ["A"]) is None


def test_sleeve_weights_splits_equally_between_sleeves_then_titles():
    w = sleeve_weights([["A", "B"], ["C", "D", "E", "F"]], invested=0.99)
    assert w["A"] == pytest.approx(0.2475) and w["B"] == pytest.approx(0.2475)
    assert w["C"] == pytest.approx(0.12375)
    assert sum(w.values()) == pytest.approx(0.99)


def test_sleeve_weights_cumulates_a_title_held_by_both_sleeves():
    w = sleeve_weights([["A", "B"], ["B", "C"]], invested=1.0)
    assert w == pytest.approx({"A": 0.25, "B": 0.5, "C": 0.25})


def test_sleeve_weights_gives_an_empty_sleeve_share_to_the_other():
    assert sleeve_weights([["A", "B"], []], invested=0.99) == pytest.approx({"A": 0.495, "B": 0.495})
    assert sleeve_weights([[], []]) == {}
    # Un doublon dans une poche ne double pas son poids.
    assert sleeve_weights([["A", "A", "B"]], invested=1.0) == pytest.approx({"A": 0.5, "B": 0.5})


def test_history_keeps_last_four_years_and_respects_publication_lag():
    h = AnnualHistory()
    for y in range(2015, 2021):
        h.add(rec(y))
    assert [r.period_end.year for r in h.records] == [2017, 2018, 2019, 2020]
    # 60 jours après la clôture de 2020 : l'exercice 2020 n'est pas encore utilisable.
    assert h.usable(datetime(2020, 12, 31) + timedelta(days=60)) is None
    ys = h.usable(datetime(2020, 12, 31) + timedelta(days=95))
    assert [r.period_end.year for r in ys] == [2020, 2019, 2018, 2017]


def test_history_resets_on_missing_year_or_unusable_record():
    h = AnnualHistory()
    for y in (2015, 2016, 2017):
        h.add(rec(y))
    h.add(rec(2019))  # 2018 manque
    assert [r.period_end.year for r in h.records] == [2019]
    h.add(rec(2020))
    h.add(None)
    assert h.records == []


def test_history_ignores_older_or_repeated_records():
    h = AnnualHistory()
    h.add(rec(2020))
    h.add(rec(2020))
    h.add(rec(2019))
    assert [r.period_end.year for r in h.records] == [2020]
