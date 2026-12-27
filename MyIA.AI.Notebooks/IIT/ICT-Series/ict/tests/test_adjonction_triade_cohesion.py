"""Tests du bras Cohésion de la triade de substrats (pré-enregistré, #8182).

Le scellé ``docs/ict/adjonction-triade-cohesion-pre-enregistrement.md`` a été
committé avant toute mesure ; ``ict/adjonction_triade_cohesion.py`` n'exécute que
le scellé, sur l'organe ``ict.reaction_diffusion`` invoqué par import.

Ces tests gardent quatre choses distinctes :

1. **le scellé** contre la dérive entre le document et le module : bras, graines,
   paramètres, seuils et règle de franchissement des huit portes ;
2. **l'instrument** : le pas générique est l'organe au bit près (G1, G8), le
   recâblage sur les quatre voisins est ``laplacian`` au bit près, les quatre
   couplages ont même arité, même ancrage et même somme nulle, les observables
   sont celles d'``ict.agency``, le comptage des taches lit le tore, et
   l'inégalité du certificat d'extinction tient sur chaque bras ;
3. **les verdicts** : fonction pure, branches disjointes et exhaustives sur les
   256 combinaisons de portes, seuils de porte recalculés depuis les lignes ;
4. **les mesures** : déterminisme, invariants de chaque ligne, table du balayage
   identique à l'étude principale à ``s = 12``, et égalité de l'artefact committé
   avec une exécution fraîche.

Aucun test ne recalibre un seuil et aucun n'attend un verdict : une prédiction
fausse du scellé (§ 9) s'écrit comme fausse dans le document de résultats, elle
n'est pas maquillée ici. Ces tests fixent l'instrument et la fidélité de
l'artefact au code, jamais le verdict.
"""

from __future__ import annotations

import ast
import dataclasses
import inspect
import itertools
import json
import math
from pathlib import Path
from typing import Any

import numpy as np
import pytest

from ict import adjonction_triade_cohesion as atc
from ict import agency
from ict import reaction_diffusion as rd

ICT_DIR = Path(__file__).resolve().parent.parent
REPO_ROOT = ICT_DIR.parent.parent.parent.parent
SEALED_DOC = REPO_ROOT / "docs" / "ict" / "adjonction-triade-cohesion-pre-enregistrement.md"
RESULTS = ICT_DIR / "results" / "adjonction_triade_cohesion_results.json"

OPERATIONAL_VERDICTS = {
    "ORGAN_PIN_FAILED",
    "NOT_REPRODUCED_WITHIN_HORIZON",
    "SIGNATURE_NOT_OBSERVED",
    "S1_READING_NOT_BLIND",
    "CARRIED_BY_COHESION",
    "REPRODUCED_BY_CAPACITY_ALONE",
}
SPECIFICATION_VERDICTS = {
    "NOT_MEASURED",
    "SUPPORTED_SPECIFICATION",
    "FALSIFIED_SPECIFICATION",
}
SEALED_TRIAD = {
    "arms_executed": 2,
    "arms_total": 3,
    "status": "INCOMPLETE_2_OF_3_ARMS_EXECUTED",
    "categorical_adjunction": "NOT_ESTABLISHED",
    "elasticite_verdict": "NOT_READ_HERE_SEE_PR_29214",
    "solidite": "NOT_EXECUTED",
}
SEALED_SCALARS = {
    "n": 96,
    "block": 12,
    "horizon": 6000,
    "F": 0.0367,
    "k": 0.0649,
    "Du": 0.16,
    "Dv": 0.08,
    "dt": 1.0,
    "noise": 0.02,
    "sustain_mean": 5e-3,
    "cv_min": 0.5,
    "rho1_min": 0.8,
    "spots_min": 2,
    "spots_max": 256,
    "spot_min_area": 4,
    "pin_steps": 200,
}
SEALED_TUPLES = {
    "sweep_sizes": (4, 12, 32, 64, 80, 96),
    "sweep_seeds": (0, 42),
    "mean_field_sizes": (12, 80, 96),
    "supercritical_sizes": (80, 96),
}


def _sealed_config_as_published() -> dict:
    """La configuration scellée telle que JSON la publie : listes, pas tuples."""
    published = dataclasses.asdict(atc.CohesionConfig())
    for name, value in published.items():
        if isinstance(value, tuple):
            published[name] = list(value)
    return published


@pytest.fixture(scope="module")
def sealed_text() -> str:
    assert SEALED_DOC.is_file(), f"scellé introuvable : {SEALED_DOC}"
    return SEALED_DOC.read_text(encoding="utf-8")


@pytest.fixture(scope="module")
def report() -> dict:
    """Une exécution complète du protocole scellé."""
    return atc.run_preregistered_study()


@pytest.fixture(scope="module")
def round_tripped(report: dict) -> dict:
    """Le rapport fraîchement calculé, passé par JSON : le format de l'artefact."""
    return json.loads(json.dumps(report, sort_keys=True, default=atc._json_default))


def _small_config(**overrides: Any) -> atc.CohesionConfig:
    """Une grille et un horizon courts, pour les contrôles qui n'ont pas à mesurer."""
    base = {
        "n": 16,
        "block": 4,
        "horizon": 5,
        "sweep_sizes": (4,),
        "mean_field_sizes": (4,),
        "supercritical_sizes": (4,),
    }
    base.update(overrides)
    return atc.CohesionConfig(**base)


# --------------------------------------------------------------------------- #
# 1. Le scellé
# --------------------------------------------------------------------------- #


def test_module_defaults_are_the_sealed_parameters() -> None:
    config = atc.CohesionConfig()
    published = dataclasses.asdict(config)
    for name, value in SEALED_SCALARS.items():
        assert published[name] == value, name
    for name, value in SEALED_TUPLES.items():
        assert published[name] == value, name
    # v_c = F + k = 0.1016 (§ 4)
    assert config.v_c == config.F + config.k
    assert config.v_c == pytest.approx(0.1016, rel=1e-12, abs=1e-15)


def test_arms_seeds_and_gates_are_the_sealed_ones() -> None:
    assert atc.ARMS == ("local", "rewired", "mean_field", "s1_uncoupled")
    assert atc.DEFAULT_SEEDS == (0, 1, 7, 42, 99)
    assert atc.GATE_NAMES == ("G1", "G2", "G3", "G4", "G5", "G6", "G7", "G8")
    assert atc.STATES == ("EXTINCT", "RESIDUAL", "SUSTAINED")
    # Le tirage du recâblage porte le numéro de l'issue (§ 3.2)
    assert atc.REWIRING_ISSUE == 8182


SEALED_LITERALS = [
    pytest.param(
        "`((x_a + x_b) + (x_c + x_d)) − 4·x_i`", id="somme-illustree-du-recablage"
    ),
    pytest.param("`numpy.random.default_rng([seed, 8182])`", id="flux-du-recablage"),
    pytest.param(
        "`integers(0, n*n, size=(n, n, 4), dtype=int64)`", id="tirage-du-recablage"
    ),
    pytest.param(
        "**quand les sources tombent sur les quatre voisins**", id="controle-bit-a-bit"
    ),
    pytest.param(
        "`GrayScott().seed(n=n, block=s, rng=numpy.random.default_rng(seed))`",
        id="germe-de-l-organe",
    ),
    pytest.param("`v_c = F + k = 0.1016`", id="certificat"),
    pytest.param("`(0, 1, 7, 42, 99)`", id="graines-de-l-etude"),
    pytest.param(
        "`s ∈ {4, 12, 32, 64, 80, 96}`, graines `(0, 42)`", id="balayage-de-taille"
    ),
    pytest.param("`5·10⁻³`", id="plancher-de-maintien"),
    pytest.param("`SUSTAINED` sur `≥ 4` des 5 graines", id="porte-G2"),
    pytest.param("`SIGNATURE` sur `≥ 4` des 5 graines", id="porte-G3"),
    pytest.param("`EXTINCT` sur `5/5` graines", id="porte-G4"),
    pytest.param("aucune `SIGNATURE` sur les `8` exécutions", id="porte-G7"),
    pytest.param("égalité **bit-à-bit** des deux champs", id="portes-G1-et-G8"),
    pytest.param("`status = INCOMPLETE_2_OF_3_ARMS_EXECUTED`", id="triade-statut"),
    pytest.param("`categorical_adjunction = NOT_ESTABLISHED`", id="triade-adjonction"),
]


@pytest.mark.parametrize("literal", SEALED_LITERALS)
def test_seal_carries_the_rule_the_module_implements(sealed_text: str, literal: str) -> None:
    """Le scellé n'est pas édité après mesure : une clause déplacée doit se voir ici."""
    assert literal in sealed_text


@pytest.mark.parametrize("name", sorted(OPERATIONAL_VERDICTS | SPECIFICATION_VERDICTS))
def test_seal_names_every_verdict_the_module_can_return(sealed_text: str, name: str) -> None:
    assert f"`{name}`" in sealed_text


def test_sealed_parameters_satisfy_the_stability_conditions() -> None:
    """§ 3.1 : `Du·dt/dx² = 0.16 ≤ 0.25` (organe) ; § 4 : `4·Dv·dt = 0.32 ≤ 1` (certificat)."""
    config = atc.CohesionConfig()
    assert config.Du * config.dt == pytest.approx(0.16, rel=1e-12, abs=1e-15)
    assert config.Du * config.dt <= 0.25
    assert 4.0 * config.Dv * config.dt == pytest.approx(0.32, rel=1e-12, abs=1e-15)
    assert 4.0 * config.Dv * config.dt <= 1.0


@pytest.mark.parametrize(
    "invalid",
    [
        pytest.param({"n": 3}, id="n-trop-petit"),
        pytest.param({"n": 513}, id="n-trop-grand"),
        pytest.param({"block": 0}, id="germe-nul"),
        pytest.param({"block": 97}, id="germe-plus-grand-que-la-grille"),
        pytest.param({"horizon": 0}, id="horizon-nul"),
        pytest.param({"pin_steps": 0}, id="pas-de-controle-nul"),
        pytest.param({"dt": 0.0}, id="dt-nul"),
        pytest.param({"F": -0.1}, id="F-negatif"),
        pytest.param({"noise": 0.5}, id="bruit-hors-borne"),
        pytest.param({"sustain_mean": 0.0}, id="plancher-nul"),
        pytest.param({"cv_min": 0.0}, id="cv-nul"),
        pytest.param({"rho1_min": 1.5}, id="rho1-hors-borne"),
        pytest.param({"spots_min": 300}, id="taches-min-max-inversees"),
        pytest.param({"spot_min_area": 0}, id="aire-minimale-nulle"),
        pytest.param({"sweep_sizes": ()}, id="balayage-vide"),
        pytest.param({"sweep_seeds": ()}, id="graines-de-balayage-vides"),
        pytest.param({"supercritical_sizes": (80, 100)}, id="sur-critique-non-balaye"),
        pytest.param({"mean_field_sizes": (12, 48)}, id="champ-moyen-non-balaye"),
    ],
)
def test_config_rejects_values_outside_the_seal(invalid: dict) -> None:
    with pytest.raises(ValueError):
        atc.CohesionConfig(**invalid)


# --------------------------------------------------------------------------- #
# 2. Instrument
# --------------------------------------------------------------------------- #


def test_neighbour_sources_are_the_four_distinct_neighbours() -> None:
    sources = atc.neighbour_sources(96)
    assert sources.shape == (96, 96, 4) and sources.dtype == np.int64
    centre = sorted(int(value) for value in sources[48, 48])
    assert centre == [4560, 4655, 4657, 4752]
    # la maille (0, 0) lit ses voisins à travers les coutures du tore
    coin = sorted(int(value) for value in sources[0, 0])
    assert coin == [1, 95, 96, 9120]
    # chaque cellule a quatre sources deux à deux distinctes, dans la grille
    ordered = np.sort(sources.reshape(96 * 96, 4), axis=1)
    assert bool(np.all(ordered[:, 1:] != ordered[:, :-1]))
    assert int(ordered.min()) == 0 and int(ordered.max()) == 96 * 96 - 1


@pytest.mark.parametrize("n", [4, 8, 12, 96])
def test_rewiring_on_the_four_neighbours_is_the_laplacian_bit_for_bit(n: int) -> None:
    """Contrôle positif de la famille d'opérateurs (§ 3.2) : même capacité, seule la topologie diffère."""
    rng = np.random.default_rng(1000 + n)
    field = rng.random((n, n))
    reference = rd.laplacian(field)
    candidate = atc.rewired_coupling(field, atc.neighbour_sources(n))
    assert np.array_equal(reference, candidate)


def test_named_deviation_is_the_left_to_right_grouping() -> None:
    """Le scellé illustre la somme par `((a+b) + (c+d))` ; `laplacian` additionne de gauche à droite.

    Les deux clauses ne peuvent pas tenir ensemble : le module écrit
    `(((a + b) + c) + d)` pour que le contrôle bit-à-bit passe. L'écart est
    nommé dans la docstring du module, avant la première mesure, et rapporté
    dans le document de résultats ; ce test l'empêche de devenir silencieux.
    """
    assert "Écart nommé, écrit ici avant la première mesure" in atc.__doc__
    assert "(((a + b) + c) + d)" in atc.__doc__

    # le corps de la fonction, lu comme arbre syntaxique : aucun appel à une
    # somme, une seule expression de retour, écrite de gauche à droite
    function = ast.parse(inspect.getsource(atc.rewired_coupling)).body[0]
    called_names = {
        getattr(call.func, "id", getattr(call.func, "attr", None))
        for call in ast.walk(function)
        if isinstance(call, ast.Call)
    }
    assert not called_names & {"sum", "reduce"}
    returns = [node for node in ast.walk(function) if isinstance(node, ast.Return)]
    assert len(returns) == 1
    # l'arbre ne garde pas les parenthèses redondantes : il garde l'ordre d'évaluation.
    # ((a + b) + c) + d est une chaîne d'additions penchée à gauche, dans l'ordre a, b, c, d.
    expression = returns[0].value
    assert isinstance(expression, ast.BinOp) and isinstance(expression.op, ast.Sub)
    assert ast.unparse(expression.right) == "4.0 * field"
    additions = []
    chain = expression.left
    while isinstance(chain, ast.BinOp) and isinstance(chain.op, ast.Add):
        additions.append(ast.unparse(chain.right))
        chain = chain.left
    additions.append(ast.unparse(chain))
    assert additions[::-1] == ["a", "b", "c", "d"]
    assert "(((a + b) + c) + d)" in inspect.getsource(atc.rewired_coupling)

    # le regroupement illustré par le scellé n'est PAS l'opérateur de l'organe au bit près
    rng = np.random.default_rng(7)
    drawn = rng.random((96, 96))
    sources = atc.neighbour_sources(96)

    def gap_and_scale(field: np.ndarray) -> tuple[float, float]:
        """Écart max au `laplacian` de l'organe, et valeur absolue max du champ."""
        flat = field.reshape(96 * 96)
        a, b, c, d = (flat[sources[:, :, index]] for index in range(4))
        illustrated = ((a + b) + (c + d)) - 4.0 * field
        gap = np.max(np.abs(illustrated - rd.laplacian(field)))
        return float(gap), float(np.max(np.abs(field)))

    flat = drawn.reshape(96 * 96)
    a, b, c, d = (flat[sources[:, :, index]] for index in range(4))
    assert not np.array_equal(((a + b) + (c + d)) - 4.0 * drawn, rd.laplacian(drawn))
    # il n'en diffère que par l'arrondi des additions, et l'écart grandit avec l'échelle
    # du champ : la borne est relative à cette échelle. Mesuré : 2·eps à l'échelle 1,
    # 6,4·eps à l'échelle 10 ; une borne absolue de 8·eps est fausse dès l'échelle 3.
    eps = np.finfo(float).eps
    for scale in (1.0, 3.0, 10.0, 1000.0):
        gap, field_max = gap_and_scale(np.asarray(drawn * scale, dtype=np.float64))
        assert gap <= 8.0 * field_max * eps


@pytest.mark.parametrize("constant", [0.1, 0.2, 0.37, 0.5, 0.9])
def test_weighted_couplings_vanish_on_a_constant_field_up_to_rounding(
    constant: float,
) -> None:
    """Somme nulle (§ 3.2) : sur un champ constant, un couplage pondéré est nul à l'arrondi près.

    La somme de quatre termes égaux n'est pas exacte pour toute valeur :
    additionnée de gauche à droite, ``(((x + x) + x) + x)`` vaut ``4x`` à moins
    de deux arrondis, soit ``7·x·u`` au plus (``u`` : demi-ulp relatif).
    L'opérateur de l'organe lui-même y est soumis ; c'est son arithmétique que
    le bras ``local`` reproduit.
    """
    field = np.full((32, 32), constant)
    bound = 8.0 * constant * np.finfo(float).eps
    weighted = (
        rd.laplacian(field),
        atc.rewired_coupling(field, atc._rewiring_sources(32, 0)),
        atc.mean_field_coupling(field),
    )
    for result in weighted:
        assert result.dtype == np.float64
        assert float(np.max(np.abs(result))) <= bound
    # somme exacte par construction : nul au bit près
    assert bool(np.all(atc.mean_field_coupling(field) == 0.0))
    assert bool(np.all(atc._no_coupling(field) == 0.0))


def test_couplings_share_arity_and_anchor() -> None:
    """Quatre sources de poids 1, un ancrage de poids -4, un ordre d'addition écrit (§ 3.2)."""
    rng = np.random.default_rng(11)
    field = rng.random((8, 8))
    flat = field.reshape(64)
    sources = atc._rewiring_sources(8, 0)
    flat_sources = sources.reshape(64, 4)
    config = atc.CohesionConfig(n=8, block=4)
    coupling = atc._coupling_of("rewired", 0, config)
    rewired = coupling(field)
    assert np.array_equal(rewired, atc.rewired_coupling(field, sources))
    rewired = rewired.reshape(64)
    for index in (0, 9, 21, 40, 63):
        a, b, c, d = (float(flat[int(value)]) for value in flat_sources[index])
        expected = ((a + b) + c) + d - 4.0 * float(flat[index])
        assert rewired[index] == expected, index
    # champ moyen : la même arité, toutes les sources au même poids exactement arrondi
    expected_mean_field = 4.0 * math.fsum(flat.tolist()) / 64.0 - 4.0 * field
    assert np.array_equal(atc.mean_field_coupling(field), expected_mean_field)
    assert np.array_equal(atc._no_coupling(field), np.zeros_like(field))


def test_bench_hands_out_exactly_the_sealed_operators() -> None:
    """Le bras `local` n'a pas sa propre implémentation : il reçoit `laplacian` lui-même."""
    config = atc.CohesionConfig(n=8, block=4)
    assert atc._coupling_of("local", 0, config) is rd.laplacian
    assert atc._coupling_of("mean_field", 0, config) is atc.mean_field_coupling
    assert atc._coupling_of("s1_uncoupled", 0, config) is atc._no_coupling
    with pytest.raises(ValueError, match="bras inconnu"):
        atc._coupling_of("global", 0, config)


def test_rewiring_draw_is_reproducible_and_uses_its_own_stream() -> None:
    drawn = atc._rewiring_sources(96, 7)
    assert drawn.shape == (96, 96, 4) and drawn.dtype == np.int64
    assert int(drawn.min()) >= 0 and int(drawn.max()) < 96 * 96
    assert np.array_equal(drawn, atc._rewiring_sources(96, 7))
    assert not np.array_equal(drawn, atc._rewiring_sources(96, 8))
    # flux dédié [seed, 8182], distinct de celui de l'état initial (graine seule)
    sealed_stream = np.random.default_rng([7, 8182]).integers(
        0, 96 * 96, size=(96, 96, 4), dtype=np.int64
    )
    assert np.array_equal(drawn, sealed_stream)


@pytest.fixture(scope="module")
def organ_fields() -> list:
    """Des champs produits par l'organe lui-même à trois stades, plus un bruit blanc."""
    organ = rd.GrayScott()
    U, V = organ.seed(n=64, block=12, rng=np.random.default_rng(3))
    fields = [V.copy()]
    for _ in range(2):
        U, V, _ = organ.run(U, V, 400)
        fields.append(V.copy())
    fields.append(np.random.default_rng(5).random((48, 48)))
    for field in fields:
        assert float(np.std(field)) > 0.0
    return fields


@pytest.mark.parametrize("index", [0, 1, 2, 3])
def test_observables_are_those_of_the_series_organ(organ_fields: list, index: int) -> None:
    """`Var` est `ict.agency.structure`, `ρ₁` est `ict.agency.spatial_autocorrelation` (§ 5)."""
    field = organ_fields[index]
    assert atc.exact_mean(field) == pytest.approx(
        float(np.mean(field)), rel=1e-12, abs=1e-15
    )
    assert atc.exact_variance(field) == pytest.approx(
        agency.structure(field), rel=1e-12, abs=1e-15
    )
    assert atc.exact_spatial_autocorrelation(field) == pytest.approx(
        agency.spatial_autocorrelation(field), rel=1e-12, abs=1e-15
    )


def test_observables_of_a_uniform_field_are_zero() -> None:
    uniform = np.full((16, 16), 0.2)
    assert atc.exact_variance(uniform) == 0.0
    assert atc.exact_spatial_autocorrelation(uniform) == 0.0
    assert agency.spatial_autocorrelation(uniform) == 0.0


def _square_field(cells: list) -> np.ndarray:
    field = np.zeros((16, 16))
    for row, column in cells:
        field[row % 16, column % 16] = 1.0
    return field


_SQUARE = [(row, column) for row in range(5, 7) for column in range(5, 7)]
_FAR_SQUARE = [(row, column) for row in range(10, 12) for column in range(10, 12)]

TORUS_CASES = [
    pytest.param(_SQUARE, 1, id="un-carre-de-4"),
    pytest.param(_SQUARE + _FAR_SQUARE, 2, id="deux-carres"),
    pytest.param(
        [(0, column) for column in range(4, 8)]
        + [(15, column) for column in range(4, 8)],
        1,
        id="tache-coupee-par-la-couture-horizontale",
    ),
    pytest.param(
        [(row, 0) for row in range(4, 8)] + [(row, 15) for row in range(4, 8)],
        1,
        id="tache-coupee-par-la-couture-verticale",
    ),
    pytest.param([(row, 7) for row in range(16)], 1, id="bande-qui-fait-le-tour"),
    pytest.param(
        [(0, 0), (0, 1), (1, 0), (15, 0), (0, 15), (15, 1), (1, 15), (15, 15)],
        1,
        id="tache-de-coin-reconstituee-par-les-deux-coutures",
    ),
    pytest.param(
        [(0, 5), (0, 6), (15, 5), (15, 6)],
        1,
        id="deux-moities-de-2-reunies-par-la-couture",
    ),
    pytest.param(
        [(0, 5), (0, 6), (15, 9), (15, 10)],
        0,
        id="deux-morceaux-de-2-non-reunis",
    ),
    pytest.param([(3, 3), (3, 4), (3, 5)], 0, id="trois-cellules-sous-l-aire-minimale"),
    pytest.param([], 0, id="masque-vide"),
]


@pytest.mark.parametrize("cells, expected", TORUS_CASES)
def test_count_spots_reads_the_torus(cells: list, expected: int) -> None:
    """Les composantes de `V > v_c/2` se comptent sur le tore, aire minimale de 4 cellules."""
    config = atc.CohesionConfig(n=16, block=4, spot_min_area=4)
    assert atc.count_spots(_square_field(cells), config) == expected


def test_count_spots_threshold_is_half_the_certificate() -> None:
    config = atc.CohesionConfig(n=16, block=4, spot_min_area=4)
    threshold = 0.5 * config.v_c
    mask = _square_field(_SQUARE) > 0
    # le seuil est strict : la valeur exacte n'entre pas dans le masque
    assert atc.count_spots(np.where(mask, threshold, 0.0), config) == 0
    assert atc.count_spots(np.where(mask, np.nextafter(threshold, 1.0), 0.0), config) == 1


@pytest.mark.parametrize("arm", atc.ARMS)
def test_extinction_certificate_holds_on_the_arm(arm: str) -> None:
    """§ 4 : dès que `max(V) ≤ v_c`, le maximum est non croissant, pour les quatre couplages."""
    config = _small_config()
    coupling = atc._coupling_of(arm, 0, config)
    rng = np.random.default_rng(5)
    U = rng.random((16, 16))
    V = rng.random((16, 16)) * config.v_c
    V[3, 3] = config.v_c
    V[3, 4] = config.v_c
    V[10:14, 10:14] = config.v_c
    maximum = float(V.max())
    assert maximum == config.v_c
    for _ in range(config.horizon):
        U, V = atc._advance(U, V, coupling, config)
        assert float(V.max()) <= maximum
        assert float(V.min()) >= 0.0 and float(U.max()) <= 1.0
        maximum = float(V.max())
    assert atc.classify(V, config)["state"] == "EXTINCT"


def test_early_stop_records_the_certified_step_and_changes_no_classification() -> None:
    """§ 4, conséquence (4.2) : l'arrêt anticipé ne peut modifier aucune classification."""
    config = atc.CohesionConfig()
    row = atc.run_arm("s1_uncoupled", 0, config.block, config)
    assert row["state"] == "EXTINCT"
    assert row["extinguished_at"] == row["steps_run"]
    assert 1 <= row["steps_run"] < config.horizon
    assert row["structured"] is False and row["signature"] is False
    assert row["diagnostics"]["cv"] is None
    assert row["diagnostics"]["rho1"] is None
    assert row["diagnostics"]["n_spots"] is None

    # la même exécution poussée jusqu'à l'horizon, sans arrêt : même état (irréversibilité)
    organ = rd.GrayScott(
        F=config.F, k=config.k, Du=config.Du, Dv=config.Dv, dt=config.dt
    )
    U, V = organ.seed(
        n=config.n, block=config.block, noise=config.noise, rng=np.random.default_rng(0)
    )
    coupling = atc._coupling_of("s1_uncoupled", 0, config)
    for _ in range(config.horizon):
        U, V = atc._advance(U, V, coupling, config)
    assert float(V.max()) <= config.v_c
    full_horizon = atc.classify(V, config)
    assert full_horizon["state"] == "EXTINCT"
    assert full_horizon["signature"] is False
    assert full_horizon["diagnostics"]["max_v"] <= row["diagnostics"]["max_v"]


def _plates(n: int) -> np.ndarray:
    field = np.zeros((n, n))
    field[8:32, 8:32] = 0.3
    field[56:80, 56:80] = 0.3
    return field


def test_state_vocabulary_on_synthetic_fields() -> None:
    """Les trois états et la signature se lisent sur les seuils scellés (§ 5)."""
    config = atc.CohesionConfig()
    n = config.n

    # éteint : le maximum sous le certificat, bornes comprises
    at_the_certificate = atc.classify(np.full((n, n), config.v_c), config)
    assert at_the_certificate["state"] == "EXTINCT"
    assert at_the_certificate["structured"] is False
    assert at_the_certificate["signature"] is False

    # soutenu et structuré : deux plaques assez grandes
    sustained = atc.classify(_plates(n), config)
    diagnostics = sustained["diagnostics"]
    assert sustained["state"] == "SUSTAINED"
    assert diagnostics["cv"] >= config.cv_min
    assert diagnostics["rho1"] >= config.rho1_min
    assert diagnostics["n_spots"] == 2
    assert sustained["structured"] is True and sustained["signature"] is True

    # soutenu mais quasi uniforme : jamais une signature
    quasi_uniform = 0.2 + 0.001 * np.random.default_rng(3).random((n, n))
    flat = atc.classify(quasi_uniform, config)
    assert flat["state"] == "SUSTAINED"
    assert flat["diagnostics"]["cv"] < config.cv_min
    assert flat["diagnostics"]["n_spots"] == 1
    assert flat["structured"] is False and flat["signature"] is False

    # structuré mais sous le plancher de maintien : résidu, sans signature
    above_floor = dataclasses.replace(config, sustain_mean=0.5)
    residual = atc.classify(_plates(n), above_floor)
    assert residual["state"] == "RESIDUAL"
    assert residual["structured"] is True and residual["signature"] is False

    # les trois critères sont une conjonction : coefficient de variation élevé,
    # une tache, mais une autocorrélation sous le seuil
    speck = np.zeros((n, n))
    speck[0:2, 0:2] = 0.3
    isolated = atc.classify(speck, config)
    assert isolated["state"] == "RESIDUAL"
    assert isolated["diagnostics"]["cv"] >= config.cv_min
    assert isolated["diagnostics"]["rho1"] < config.rho1_min
    assert isolated["diagnostics"]["n_spots"] == 1
    assert isolated["structured"] is False and isolated["signature"] is False


def test_organ_pins_hold_on_another_grid_horizon_and_regime() -> None:
    """Le contrôle de l'organe n'est propre ni à la grille 96 ni au jeu de paramètres scellé."""
    expected = {"G1": {"steps": 50, "passed": True}, "G8": {"steps": 300, "passed": True}}
    assert atc.organ_pins(_small_config(horizon=300, pin_steps=50)) == expected
    other_regime = _small_config(
        horizon=300, pin_steps=50, dt=0.5, F=0.03, k=0.062, Du=0.2, Dv=0.1
    )
    assert atc.organ_pins(other_regime) == expected


# --------------------------------------------------------------------------- #
# 3. Portes et verdicts
# --------------------------------------------------------------------------- #


def _all_true() -> dict:
    return {gate: True for gate in atc.GATE_NAMES}


def test_verdicts_when_every_gate_passes() -> None:
    verdicts = atc.derive_verdicts(_all_true())
    assert verdicts["operational"] == "CARRIED_BY_COHESION"
    assert verdicts["specification"] == "SUPPORTED_SPECIFICATION"
    assert verdicts["triad"] == SEALED_TRIAD


@pytest.mark.parametrize(
    "failed, operational, specification",
    [
        pytest.param(
            ("G7",), "REPRODUCED_BY_CAPACITY_ALONE", "SUPPORTED_SPECIFICATION", id="G7-seule"
        ),
        pytest.param(
            ("G6",), "REPRODUCED_BY_CAPACITY_ALONE", "SUPPORTED_SPECIFICATION", id="G6-seule"
        ),
        pytest.param(
            ("G5",), "REPRODUCED_BY_CAPACITY_ALONE", "SUPPORTED_SPECIFICATION", id="G5-seule"
        ),
        pytest.param(
            ("G4",), "S1_READING_NOT_BLIND", "FALSIFIED_SPECIFICATION", id="G4-seule"
        ),
        pytest.param(
            ("G3",), "SIGNATURE_NOT_OBSERVED", "FALSIFIED_SPECIFICATION", id="G3-seule"
        ),
        pytest.param(
            ("G2",), "NOT_REPRODUCED_WITHIN_HORIZON", "SUPPORTED_SPECIFICATION",
            id="G2-seule",
        ),
        pytest.param(("G1",), "ORGAN_PIN_FAILED", "NOT_MEASURED", id="G1-seule"),
        pytest.param(("G8",), "ORGAN_PIN_FAILED", "NOT_MEASURED", id="G8-seule"),
    ],
)
def test_each_gate_decides_its_own_branch(
    failed: tuple, operational: str, specification: str
) -> None:
    gates = _all_true()
    for gate in failed:
        gates[gate] = False
    verdicts = atc.derive_verdicts(gates)
    assert verdicts["operational"] == operational
    assert verdicts["specification"] == specification


def test_a_failed_organ_pin_dominates_every_other_verdict() -> None:
    """`ORGAN_PIN_FAILED` est un échec d'instrument : il domine toutes les autres portes."""
    others = ("G2", "G3", "G4", "G5", "G6", "G7")
    for failed_pin in ("G1", "G8"):
        for values in itertools.product((False, True), repeat=len(others)):
            gates = dict(zip(others, values))
            gates["G1"] = True
            gates["G8"] = True
            gates[failed_pin] = False
            verdicts = atc.derive_verdicts(gates)
            assert verdicts["operational"] == "ORGAN_PIN_FAILED"
            assert verdicts["specification"] == "NOT_MEASURED"


def test_verdict_branches_are_disjoint_and_exhaustive() -> None:
    """Les 256 combinaisons de portes, contre l'ordre d'évaluation du scellé (§ 8)."""
    seen_operational = set()
    seen_specification = set()
    for values in itertools.product((False, True), repeat=8):
        gates = dict(zip(atc.GATE_NAMES, values))
        verdicts = atc.derive_verdicts(gates)
        measured = gates["G1"] and gates["G8"]

        # lecture indépendante des deux tables du scellé (§ 8.1, § 8.2), dans l'ordre écrit
        if not measured:
            expected_operational = "ORGAN_PIN_FAILED"
        elif not gates["G2"]:
            expected_operational = "NOT_REPRODUCED_WITHIN_HORIZON"
        elif not gates["G3"]:
            expected_operational = "SIGNATURE_NOT_OBSERVED"
        elif not gates["G4"]:
            expected_operational = "S1_READING_NOT_BLIND"
        elif gates["G5"] and gates["G6"] and gates["G7"]:
            expected_operational = "CARRIED_BY_COHESION"
        else:
            expected_operational = "REPRODUCED_BY_CAPACITY_ALONE"
        if not measured:
            expected_specification = "NOT_MEASURED"
        elif gates["G3"] and gates["G4"]:
            expected_specification = "SUPPORTED_SPECIFICATION"
        else:
            expected_specification = "FALSIFIED_SPECIFICATION"

        assert verdicts["operational"] == expected_operational, gates
        assert verdicts["specification"] == expected_specification, gates
        assert verdicts["triad"] == SEALED_TRIAD, gates
        seen_operational.add(verdicts["operational"])
        seen_specification.add(verdicts["specification"])

    # chaque branche nommée par le scellé est atteinte par au moins une combinaison
    assert seen_operational == OPERATIONAL_VERDICTS
    assert seen_specification == SPECIFICATION_VERDICTS


def test_gates_follow_the_sealed_rules_from_the_rows(report: dict) -> None:
    """Les huit portes se recalculent depuis les lignes, avec les règles du § 7."""
    config = atc.CohesionConfig(**report["config"])
    rows, sweep = report["rows"], report["sweep"]

    def arm_rows(table: list, arm: str) -> list:
        return [row for row in table if row["arm"] == arm]

    seeds = len(atc.DEFAULT_SEEDS)
    supercritical = [
        row
        for row in sweep
        if row["arm"] in ("mean_field", "rewired")
        and row["size"] in config.supercritical_sizes
    ]
    assert len(supercritical) == 8
    counts = {
        "G2": {
            "passed": sum(row["state"] == "SUSTAINED" for row in arm_rows(rows, "local")),
            "total": seeds,
        },
        "G3": {
            "passed": sum(row["signature"] for row in arm_rows(rows, "local")),
            "total": seeds,
        },
        "G4": {
            "passed": sum(row["state"] == "EXTINCT" for row in arm_rows(rows, "s1_uncoupled")),
            "total": seeds,
        },
        "G5": {
            "passed": sum(not row["signature"] for row in arm_rows(rows, "mean_field")),
            "total": seeds,
        },
        "G6": {
            "passed": sum(not row["signature"] for row in arm_rows(rows, "rewired")),
            "total": seeds,
        },
        "G7": {"passed": sum(not row["signature"] for row in supercritical), "total": 8},
    }
    assert report["pass_counts"] == counts
    expected_gates = {
        "G1": report["pins"]["G1"]["passed"],
        "G2": counts["G2"]["passed"] >= 4,
        "G3": counts["G3"]["passed"] >= 4,
        "G4": counts["G4"]["passed"] == seeds,
        "G5": counts["G5"]["passed"] == seeds,
        "G6": counts["G6"]["passed"] == seeds,
        "G7": counts["G7"]["passed"] == 8,
        "G8": report["pins"]["G8"]["passed"],
    }
    assert report["gates"] == expected_gates
    assert report["verdicts"] == atc.derive_verdicts(report["gates"])


def test_organ_pins_at_the_sealed_steps(report: dict) -> None:
    pins = report["pins"]
    assert pins == {
        "G1": {"steps": 200, "passed": True},
        "G8": {"steps": 6000, "passed": True},
    }
    assert report["gates"]["G1"] is True and report["gates"]["G8"] is True


# --------------------------------------------------------------------------- #
# 4. Mesures
# --------------------------------------------------------------------------- #


def test_report_publishes_the_protocol(report: dict) -> None:
    """Le protocole publié est le scellé, inchangé : aucun réglage après mesure (§ 3.5)."""
    assert report["reference"] == {
        "seal": "docs/ict/adjonction-triade-cohesion-pre-enregistrement.md",
        "prototype": "docs/ict/strates-as-adjunctions-prototype.md",
        "substrate": "ict.reaction_diffusion",
        "observables": "ict.agency.structure / ict.agency.spatial_autocorrelation",
        "source_issue": 8182,
        "artery_issue": 4588,
        "sister_pr": 29214,
    }
    assert report["config"] == dataclasses.asdict(atc.CohesionConfig())
    assert report["seeds"] == [0, 1, 7, 42, 99]
    assert set(report) == {
        "reference", "config", "seeds", "rows", "sweep", "pins", "gates",
        "pass_counts", "verdicts", "aggregate",
    }
    assert report["verdicts"]["operational"] in OPERATIONAL_VERDICTS
    assert report["verdicts"]["specification"] in SPECIFICATION_VERDICTS
    assert report["verdicts"]["triad"] == SEALED_TRIAD


def test_main_study_runs_four_arms_on_the_five_seeds(report: dict) -> None:
    config = atc.CohesionConfig(**report["config"])
    rows = report["rows"]
    executed = {(row["seed"], row["arm"]) for row in rows}
    assert executed == {(seed, arm) for seed in atc.DEFAULT_SEEDS for arm in atc.ARMS}
    assert len(rows) == len(executed) == 20
    assert all(row["size"] == config.block for row in rows)


def test_sweep_runs_the_sealed_sizes_seeds_and_arms(report: dict) -> None:
    config = atc.CohesionConfig(**report["config"])
    expected = {
        (size, seed, arm)
        for size in config.sweep_sizes
        for seed in config.sweep_seeds
        for arm in atc.ARMS
        if arm != "mean_field" or size in config.mean_field_sizes
    }
    assert {(row["size"], row["seed"], row["arm"]) for row in report["sweep"]} == expected
    assert len(report["sweep"]) == len(expected) == 42


def test_every_row_respects_the_sealed_invariants(report: dict) -> None:
    config = atc.CohesionConfig(**report["config"])
    for row in report["rows"] + report["sweep"]:
        place = (row["arm"], row["seed"], row["size"])
        diagnostics = row["diagnostics"]
        assert row["arm"] in atc.ARMS, place
        assert row["state"] in atc.STATES, place
        assert 0.0 <= diagnostics["mean_v"] <= diagnostics["max_v"] <= 1.0, place
        if row["state"] == "EXTINCT":
            # (4.2) : le pas d'arrêt certifié est enregistré
            assert row["extinguished_at"] == row["steps_run"], place
            assert 1 <= row["steps_run"] <= config.horizon, place
            assert diagnostics["max_v"] <= config.v_c, place
            assert diagnostics["cv"] is None, place
            assert diagnostics["rho1"] is None, place
            assert diagnostics["n_spots"] is None, place
            assert row["structured"] is False and row["signature"] is False, place
        else:
            assert row["extinguished_at"] is None, place
            assert row["steps_run"] == config.horizon, place
            assert diagnostics["max_v"] > config.v_c, place
            structured = bool(
                diagnostics["cv"] >= config.cv_min
                and diagnostics["rho1"] >= config.rho1_min
                and config.spots_min <= diagnostics["n_spots"] <= config.spots_max
            )
            assert row["structured"] is structured, place
            sustained = diagnostics["mean_v"] >= config.sustain_mean
            assert (row["state"] == "SUSTAINED") is sustained, place
            assert (row["state"] == "RESIDUAL") is not sustained, place
            assert row["signature"] is (sustained and structured), place


def test_sweep_reproduces_the_main_study_exactly_at_the_study_size(report: dict) -> None:
    """Deux chemins de code, un seul résultat (§ 10)."""
    config = atc.CohesionConfig(**report["config"])
    assert config.block in config.sweep_sizes
    main_rows = {
        (row["seed"], row["arm"]): row
        for row in report["rows"]
        if row["seed"] in config.sweep_seeds
    }
    assert len(main_rows) == len(config.sweep_seeds) * len(atc.ARMS)
    sweep_rows = {
        (row["seed"], row["arm"]): row
        for row in report["sweep"]
        if row["size"] == config.block
    }
    assert sweep_rows == main_rows


def test_aggregate_counts_the_rows(report: dict) -> None:
    aggregate = report["aggregate"]
    rows, sweep = report["rows"], report["sweep"]
    assert set(aggregate) == {"main", "sweep"}
    for arm in atc.ARMS:
        main_rows = [row for row in rows if row["arm"] == arm]
        summary = aggregate["main"][arm]
        assert summary["executions"] == len(main_rows) == 5
        assert set(summary["states"]) == set(atc.STATES)
        assert sum(summary["states"].values()) == len(main_rows)
        assert summary["signature"] == sum(row["signature"] for row in main_rows)
        assert summary["median_mean_v"] == pytest.approx(
            float(np.median([row["diagnostics"]["mean_v"] for row in main_rows])),
            rel=1e-12,
            abs=1e-15,
        )
        # le champ moyen n'est balayé qu'aux tailles où le réacteur allume (§ 6)
        swept_sizes = (
            report["config"]["mean_field_sizes"]
            if arm == "mean_field"
            else report["config"]["sweep_sizes"]
        )
        assert sorted(int(size) for size in aggregate["sweep"][arm]) == sorted(swept_sizes)
        for size, by_size in aggregate["sweep"][arm].items():
            sweep_rows = [
                row for row in sweep if row["arm"] == arm and row["size"] == int(size)
            ]
            assert by_size["executions"] == len(sweep_rows) == 2, (arm, size)


def test_study_is_deterministic() -> None:
    """Deux exécutions d'un même protocole, même processus : même résultat au bit près."""
    mini = _small_config(
        horizon=40,
        pin_steps=10,
        sweep_sizes=(4, 8),
        mean_field_sizes=(8,),
        supercritical_sizes=(8,),
    )
    first = json.dumps(atc.run_preregistered_study(mini), sort_keys=True)
    second = json.dumps(atc.run_preregistered_study(mini), sort_keys=True)
    assert first == second

    # un chemin à l'horizon scellé, sur la grille scellée, n'a pas d'état caché
    sealed = atc.CohesionConfig()
    single = json.dumps(atc.run_arm("local", 1, sealed.block, sealed), sort_keys=True)
    assert single == json.dumps(atc.run_arm("local", 1, sealed.block, sealed), sort_keys=True)


def _assert_payload_matches(expected: Any, actual: Any, path: str = "$") -> None:
    """Comparaison récursive : discret exact, flottants en tolérance croisée plateforme.

    ``bool`` est testé avant ``int`` et ``float`` (sous-classe de ``int`` en
    Python) ; un échange int <-> float est une dérive de schéma, pas un écart
    d'ULP, et doit échouer.
    """
    if isinstance(expected, bool) or isinstance(actual, bool):
        assert isinstance(expected, bool) and isinstance(actual, bool), path
        assert expected == actual, path
    elif isinstance(expected, (int, float)) and isinstance(actual, (int, float)):
        assert type(expected) is type(actual), path
        assert actual == pytest.approx(expected, rel=1e-12, abs=1e-15), path
    elif isinstance(expected, dict):
        assert isinstance(actual, dict), path
        assert set(actual) == set(expected), path
        for key in expected:
            _assert_payload_matches(expected[key], actual[key], f"{path}.{key}")
    elif isinstance(expected, list):
        assert isinstance(actual, list), path
        assert len(actual) == len(expected), path
        for index, item in enumerate(expected):
            _assert_payload_matches(item, actual[index], f"{path}[{index}]")
    else:
        assert actual == expected, path


def test_committed_artefact_matches_a_fresh_execution(round_tripped: dict) -> None:
    """§ 10 : l'artefact committé est ce que le code produit, rel = 1e-12, abs = 1e-15."""
    if not RESULTS.is_file():
        pytest.skip(f"artefact non encore généré : {RESULTS}")
    committed = json.loads(RESULTS.read_text(encoding="utf-8"))
    _assert_payload_matches(committed, round_tripped)


def test_committed_artefact_is_the_sealed_protocol() -> None:
    """Sans ré-exécution : l'artefact committé porte le scellé, pas un réglage après mesure."""
    if not RESULTS.is_file():
        pytest.skip(f"artefact non encore généré : {RESULTS}")
    committed = json.loads(RESULTS.read_text(encoding="utf-8"))
    assert committed["config"] == _sealed_config_as_published()
    assert committed["seeds"] == [0, 1, 7, 42, 99]
    assert len(committed["rows"]) == 20
    assert len(committed["sweep"]) == 42
    assert set(committed["gates"]) == set(atc.GATE_NAMES)
    assert committed["verdicts"] == atc.derive_verdicts(committed["gates"])
    assert committed["reference"]["seal"] == "docs/ict/adjonction-triade-cohesion-pre-enregistrement.md"
