"""Tests de la transcription 15k et de la mesure d'obstruction native.

Deux etages, dans cet ordre :

1. **La transcription** (`ict/recollement_15k.py`) reproduit les sorties
   **committees** du carnet `ICT-15k-RecollementMacroCells-Python.ipynb`
   (cellules 4, 7, 10 et 13) : calibration B3/S23, corpus frontiere et soupe
   graine 7, marges 0 et 1. Les valeurs attendues ne sont pas recopiees a la
   main : elles sont **extraites du carnet** au moment du test, puis confrontees
   au moteur. Si le carnet change, le test change avec lui ; si le moteur
   derive, le test rougit.
2. **La mesure** (`ict/measure_15k_native.py`) reproduit l'agregat committe
   (`ict/results/ict15k_native_aggregate.json`) : graine 7 re-executee en
   entier, bloc `verdict` recalcule depuis les champs, taille sous le plafond
   de 512 Ko de la regle `results-artifact-policy`.
"""

from __future__ import annotations

import json
from pathlib import Path
from typing import Any, Dict

import numpy as np
import pytest

from ict import measure_15k_native, recollement_15k

NOTEBOOK = (
    Path(__file__).parents[2]
    / "ICT-15-IntegratedComplexity"
    / "ICT-15k-RecollementMacroCells-Python.ipynb"
)
RESULTS = Path(__file__).parents[1] / "results" / "ict15k_native_aggregate.json"

MAX_ARTIFACT_BYTES = 512 * 1024


def notebook_output_text(cell_indices: tuple[int, ...] = (4, 7, 10, 13)) -> str:
    """Texte des sorties committees des cellules visees du carnet."""
    notebook = json.loads(NOTEBOOK.read_text(encoding="utf-8"))
    chunks = []
    for index in cell_indices:
        cell = notebook["cells"][index]
        assert cell["cell_type"] == "code", f"cellule {index} : code attendu"
        assert cell["outputs"], f"cellule {index} : sorties committees attendues (regle C.2)"
        for output in cell["outputs"]:
            if "text" in output:
                chunks.append("".join(output["text"]))
            data = output.get("data", {})
            if "text/plain" in data:
                chunks.append("".join(data["text/plain"]))
    return "\n".join(chunks)


@pytest.fixture(scope="module")
def notebook_text() -> str:
    return notebook_output_text()


@pytest.fixture(scope="module")
def aggregate() -> Dict[str, Any]:
    return json.loads(RESULTS.read_text(encoding="utf-8"))


# --------------------------------------------------------------------------
# 1. La transcription contre les sorties committees du carnet
# --------------------------------------------------------------------------


def test_calibration_b3_s23(notebook_text: str) -> None:
    """Cellule 4 : les trois constantes canoniques du moteur B3/S23."""
    assert "blinker : periode            = 2" in notebook_text
    assert "bloc 2x2: periode            = 1" in notebook_text
    assert "glider  : pas / case diag.   = 4" in notebook_text

    assert recollement_15k.periode(recollement_15k.blinker) == 2
    assert recollement_15k.periode(np.ones((2, 2), dtype=bool)) == 1
    assert recollement_15k.pas_diagonal(recollement_15k.glider) == 4


def test_cellule_7_la_frontiere_distingue_deux_interieurs_identiques(notebook_text: str) -> None:
    """Cellule 7 : meme interieur, patchs differents, valeur locale vs isolee."""
    assert "Interieur A == interieur B : True" in notebook_text
    assert "Patch A == patch B         : False" in notebook_text
    assert "Locale de A == isolee : True | locale de B == isolee : False" in notebook_text

    engine = recollement_15k
    g = engine.corpus_frontiere()
    gp = np.pad(g, 1)
    interior_a, interior_b = g[8:12, 12:16], g[8:12, 44:48]
    patch_a, patch_b = gp[8:14, 12:18], gp[8:14, 44:50]

    assert np.array_equal(interior_a, interior_b)
    assert not np.array_equal(patch_a, patch_b)
    assert np.array_equal(
        engine.valeur_locale(patch_a, 4), engine.valeur_isolee(interior_a, 4)
    )
    assert not np.array_equal(
        engine.valeur_locale(patch_b, 4), engine.valeur_isolee(interior_b, 4)
    )


@pytest.mark.parametrize(
    ("marge", "attendu", "profit_attendu"),
    [
        # Cellule 10 (recollement sain) : zero divergence, zero profit.
        (1, {"transports": 4024, "transports_faux": 0, "divergences": 0,
             "etapes_fausses": 0, "cles": 72, "premiere_divergence": None}, 0),
        # Cellule 13 (recollement casse) : la frontiere oubliee fabrique le defaut.
        (0, {"transports": 4068, "transports_faux": 46, "divergences": 90,
             "etapes_fausses": 14, "cles": 28, "premiere_divergence": 1}, 66),
    ],
)
def test_corpus_frontiere_marges_0_et_1(
    marge: int, attendu: Dict[str, Any], profit_attendu: int
) -> None:
    """Cellules 10 et 13 sur le corpus frontiere (T=16, m=4)."""
    stats, profit = recollement_15k.experience(recollement_15k.corpus_frontiere(), 4, marge, 16)
    assert stats == attendu
    assert profit == profit_attendu


@pytest.mark.parametrize(
    ("marge", "attendu", "profit_attendu"),
    [
        (1, {"transports": 1410, "transports_faux": 0, "divergences": 0,
             "etapes_fausses": 0, "cles": 6270, "premiere_divergence": None}, 0),
        (0, {"transports": 4209, "transports_faux": 2520, "divergences": 19415,
             "etapes_fausses": 30, "cles": 3471, "premiere_divergence": 1}, 6347),
    ],
)
def test_soupe_graine_7_marges_0_et_1(
    marge: int, attendu: Dict[str, Any], profit_attendu: int
) -> None:
    """Cellules 10 et 13 sur la soupe graine 7 (T=30, m=4, densite 0.35)."""
    soup = recollement_15k.soupe(7, n=64, d=0.35)
    stats, profit = recollement_15k.experience(soup, 4, marge, 30)
    assert stats == attendu
    assert profit == profit_attendu


def test_les_valeurs_pinnes_viennent_du_carnet(notebook_text: str) -> None:
    """Chaque nombre pinne ci-dessus est present dans les sorties committees."""
    for needle in (
        "'transports': 4024, 'transports_faux': 0, 'divergences': 0",
        "'transports': 1410, 'transports_faux': 0, 'divergences': 0",
        "'transports': 4068, 'transports_faux': 46, 'divergences': 90",
        "'transports': 4209, 'transports_faux': 2520, 'divergences': 19415",
        "'cles': 3471",
        "profit_bookmaker=6347",
        "profit_bookmaker=66",
    ):
        assert needle in notebook_text, f"absent des sorties committees : {needle}"


def test_sensibilite_a_une_petite_soupe() -> None:
    """Le defaut ne depend ni de la taille 64x64 ni de la graine 7.

    Temoin de sensibilite : sur une soupe 32x32, marge 1 reste exacte et
    marge 0 diverge des le premier pas. Sans cela, le test de non-regression
    pourrait passer sur un moteur qui ne mesure qu'un cas particulier.
    """
    soup = recollement_15k.soupe(3, n=32, d=0.35)

    stats_sain, profit_sain = recollement_15k.experience(soup, 4, 1, 12)
    assert stats_sain["divergences"] == 0
    assert stats_sain["transports_faux"] == 0
    assert profit_sain == 0

    stats_casse, _ = recollement_15k.experience(soup, 4, 0, 12)
    assert stats_casse["divergences"] > 0
    assert stats_casse["premiere_divergence"] == 1


def test_experience_est_deterministe() -> None:
    """Deux executions donnent le meme compte : la memo est locale, pas globale."""
    soup = recollement_15k.soupe(11, n=32, d=0.35)
    first = recollement_15k.experience(soup, 4, 0, 6)
    second = recollement_15k.experience(soup, 4, 0, 6)
    assert first == second


# --------------------------------------------------------------------------
# 2. La mesure contre l'agregat committe
# --------------------------------------------------------------------------


def test_agregat_committe_est_sous_le_plafond(aggregate: Dict[str, Any]) -> None:
    """`results-artifact-policy` : un nouvel artefact sous 512 Ko."""
    assert RESULTS.stat().st_size < MAX_ARTIFACT_BYTES
    assert aggregate["protocol"]["seeds"] == [0, 1, 7, 42, 99, 100, 200, 300, 400]
    assert aggregate["protocol"]["m"] == 4
    assert aggregate["protocol"]["T"] == 30


def test_agregat_committe_porte_la_mesure(aggregate: Dict[str, Any]) -> None:
    """Les chiffres cites par le document, au champ."""
    reference = aggregate["reference"]
    assert reference["D"]["median"] == 18467
    assert reference["F"]["median"] == 2520
    assert reference["P"]["median"] == 6255
    assert reference["premiere_divergence_step1"] == 9

    # Temoin sain : marge 1 ne diverge sur aucune graine.
    assert aggregate["healthy"]["D"]["max"] == 0
    assert aggregate["healthy"]["F"]["max"] == 0

    # Fermeture : la dose 1 retire moins de 1 % ; seule la dose 256 trivialise.
    oracle = aggregate["oracle"]
    assert oracle["1"]["part_removed"]["median"] == pytest.approx(0.00812165, abs=5e-9)
    assert oracle["1"]["n_trivial"] == 0
    assert all(oracle[str(dose)]["n_trivial"] == 0 for dose in (1, 8, 32, 64, 128))
    assert oracle["256"]["n_trivial"] == 9
    assert oracle["256"]["part_removed"]["median"] == 1.0

    # Controle adverse : une macrocell tiree au hasard porte une part de l'effet
    # de la meilleure, ce qui interdit de lire la dose 1 comme un placement.
    assert aggregate["const_dose1"]["part_removed"]["median"] == pytest.approx(
        0.00341149, abs=5e-9
    )

    # Tranche statique : le meilleur ouvert porte moins de 2 % des divergences,
    # et tout le support les retire.
    assert aggregate["slice_state_29"]["best_open_share"]["median"] < 0.02
    assert aggregate["slice_state_29"]["after_full_support"]["max"] == 0
    assert aggregate["slice_state_30"]["after_full_support"]["max"] == 0


def test_verdict_se_recalcule_depuis_les_champs(aggregate: Dict[str, Any]) -> None:
    """Le bloc `verdict` est derive, pas tape a la main."""
    recomputed = measure_15k_native.compute_verdict(
        aggregate, len(aggregate["per_seed"])
    )
    assert recomputed == aggregate["verdict"]
    assert recomputed["closure_dose"] == 256
    assert recomputed["closure_requires_whole_support"] is True
    assert recomputed["doses_that_trivialize_the_class"]["256"] == 9
    assert recomputed["random_pick_share_of_oracle"] == pytest.approx(0.42, abs=0.01)


def test_reproduction_graine_7(aggregate: Dict[str, Any]) -> None:
    """Re-execute la graine 7 et la confronte a la ligne committe.

    C'est la preuve que l'agregat committe est falsifiable : le test ne le lit
    pas, il le refabrique. Les champs flottants se comparent a l'identique
    (meme code, meme graine, pas de dependance a l'horloge ni au hasard ambiant).
    """
    engine = measure_15k_native.load_engine()
    reproduced = measure_15k_native.run_seed(engine, 7)
    committed = next(row for row in aggregate["per_seed"] if row["seed"] == 7)

    for field in ("D", "F", "P", "transports", "cles", "support", "bad_keys",
                  "premiere_divergence", "etapes_fausses"):
        assert reproduced[field] == committed[field], field

    assert reproduced["trace_equals_plain_run"] is True

    for dose in ("1", "8", "32", "64", "128", "256"):
        assert reproduced["oracle"][dose]["part_removed"] == pytest.approx(
            committed["oracle"][dose]["part_removed"], abs=1e-12
        )
        assert reproduced["oracle"][dose]["trivial"] == committed["oracle"][dose]["trivial"]

    assert reproduced["const_dose1"]["index"] == committed["const_dose1"]["index"]
    assert reproduced["const_dose1"]["part_removed"] == pytest.approx(
        committed["const_dose1"]["part_removed"], abs=1e-12
    )

    for label in ("state_29_predict_30", "state_30_predict_31"):
        for field in ("divergence", "support", "after_top1", "after_full_support"):
            assert reproduced["slice"][label][field] == committed["slice"][label][field], (
                label,
                field,
            )
