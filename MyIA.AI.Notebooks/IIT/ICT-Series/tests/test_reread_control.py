"""Controle du module de relecture et de la garde d'appariement SAE (#35181).

Trois familles de tests :

* les metriques de divergence (positions, longueur, temoin etranger) ;
* le test de permutation : un alignement reel depasse la distribution nulle,
  une redistribution au hasard ne la depasse pas ;
* la garde d'appariement SAE / modele : le cas exact passe, l'appariement
  trompeur (meme ``d_model``, profondeur differente) est refuse, et le mode
  jumeau exige la lignee declaree **et** l'egalite d'architecture.
"""

import os
import sys

import numpy as np
import pytest

sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))

from ict.reread_metrics import (  # noqa: E402
    divergence_positions,
    permutation_null_spearman,
    signed_contrast,
)
from ict.sae_traces import check_sae_pairing, normalize_model_id  # noqa: E402

# Faits d'architecture mesures sur les config.json de Hugging Face (28/12).
FACTS_17B = {"d_model": 2048, "n_layers": 28, "vocab_size": 151936}
FACTS_2B = {"d_model": 2048, "n_layers": 24, "vocab_size": 151936}
SAE_17B = {"base_model": "Qwen/Qwen3-1.7B-Base", "d_model": 2048,
           "num_layers": 28, "d_sae": 32768, "k": 50}
SAE_2B = {"base_model": "Qwen/Qwen3.5-2B-Base", "d_model": 2048,
          "num_layers": 24, "d_sae": 32768, "k": 50}


# --------------------------------------------------------------------------- #
# Divergence
# --------------------------------------------------------------------------- #
def test_divergence_positions_identique():
    stats = divergence_positions([1, 2, 3, 4], [1, 2, 3, 4])
    assert stats["n_positions"] == 4
    assert stats["n_divergent"] == 0
    assert stats["share"] == 0.0
    assert stats["first_divergent_index"] == -1
    assert stats["n_length_mismatch"] == 0


def test_divergence_positions_compte_les_ecarts():
    stats = divergence_positions([1, 2, 3, 4], [1, 9, 3, 8])
    assert stats["n_divergent"] == 2
    assert stats["share"] == pytest.approx(0.5)
    assert stats["first_divergent_index"] == 1


def test_divergence_positions_rapporte_le_decalage_de_longueur():
    """Deux suites de longueurs differentes : le manque est dit, pas masque."""
    stats = divergence_positions([1, 2, 3, 4, 5], [1, 2, 3])
    assert stats["n_positions"] == 3
    assert stats["n_length_mismatch"] == 2
    assert stats["n_reference"] == 5
    assert stats["n_replay"] == 3


def test_divergence_positions_serie_vide():
    stats = divergence_positions([], [])
    assert stats["n_positions"] == 0
    assert stats["share"] == 0.0


# --------------------------------------------------------------------------- #
# Contraste signe
# --------------------------------------------------------------------------- #
def test_signed_contrast_signe():
    a = np.array([3.0, 0.0, 1.0])
    b = np.array([1.0, 0.0, 4.0])
    assert list(signed_contrast(a, b)) == [2.0, 0.0, -3.0]


def test_signed_contrast_tailles_differentes():
    with pytest.raises(ValueError):
        signed_contrast(np.zeros(3), np.zeros(4))


# --------------------------------------------------------------------------- #
# Test de permutation
# --------------------------------------------------------------------------- #
def test_permutation_null_alignement_reel_depasse_la_nulle():
    rng = np.random.default_rng(0)
    base = rng.normal(size=64)
    twin = base * 2.0 + rng.normal(scale=0.05, size=64)
    verdict = permutation_null_spearman(base, twin, n_perm=200, seed=1)
    assert verdict["observed"] > 0.9
    assert verdict["exceeds_null_max"] is True
    assert verdict["p_value"] < 0.01


def test_permutation_null_redistribution_ne_depasse_pas():
    """Le temoin : memes valeurs, association detruite -- le seuil se lit."""
    rng = np.random.default_rng(3)
    base = rng.normal(size=64)
    twin = rng.normal(size=64)
    verdict = permutation_null_spearman(base, twin, n_perm=200, seed=1)
    assert verdict["exceeds_null_max"] is False


def test_permutation_null_panel_trop_petit_refuse():
    with pytest.raises(ValueError):
        permutation_null_spearman([1.0], [2.0])


# --------------------------------------------------------------------------- #
# Garde d'appariement
# --------------------------------------------------------------------------- #
def test_normalize_model_id_ignore_organisation_et_casse():
    assert normalize_model_id("Qwen/Qwen3-1.7B-Base") == normalize_model_id(
        "qwen3-1-7b-base")


def test_appariement_exact_passe():
    verdict = check_sae_pairing(SAE_17B, FACTS_17B, "Qwen/Qwen3-1.7B-Base",
                                "Qwen/SAE-Res-Qwen3-1.7B-Base-W32K-L0_50")
    assert verdict["mode"] == "exact"


def test_appariement_trompeur_refuse():
    """Le defaut mesure : meme d_model, profondeur differente.

    Qwen3-1.7B-Base et Qwen3.5-2B-Base ont tous deux d_model = 2048 ; la
    seule garde d_model laisse passer le SAE du 1,7 B sur le 2 B.
    """
    with pytest.raises(ValueError):
        check_sae_pairing(SAE_17B, FACTS_2B, "Qwen/Qwen3.5-2B-Base",
                          "Qwen/SAE-Res-Qwen3-1.7B-Base-W32K-L0_50")


def test_appariement_sans_base_model_refuse():
    with pytest.raises(ValueError):
        check_sae_pairing({"d_model": 2048, "num_layers": 28}, FACTS_17B,
                          "Qwen/Qwen3-1.7B-Base", "sae/quelconque")


def test_mode_jumeau_refuse_sans_lignee():
    with pytest.raises(ValueError):
        check_sae_pairing(SAE_17B, FACTS_17B, "Qwen/Qwen3-1.7B",
                          "Qwen/SAE-Res-Qwen3-1.7B-Base-W32K-L0_50",
                          allow_sibling=True, base_facts=FACTS_17B,
                          lineage=None)


def test_mode_jumeau_refuse_une_autre_lignee():
    with pytest.raises(ValueError):
        check_sae_pairing(SAE_17B, FACTS_17B, "Qwen/Qwen3-1.7B",
                          "Qwen/SAE-Res-Qwen3-1.7B-Base-W32K-L0_50",
                          allow_sibling=True, base_facts=FACTS_17B,
                          lineage="Qwen/Qwen3.5-2B-Base")


def test_mode_jumeau_refuse_une_architecture_differente():
    with pytest.raises(ValueError):
        check_sae_pairing(SAE_17B, FACTS_2B, "Qwen/Qwen3-1.7B",
                          "Qwen/SAE-Res-Qwen3-1.7B-Base-W32K-L0_50",
                          allow_sibling=True, base_facts=FACTS_17B,
                          lineage="Qwen/Qwen3-1.7B-Base")


def test_mode_jumeau_passe_avec_lignee_et_architecture():
    verdict = check_sae_pairing(SAE_17B, FACTS_17B, "Qwen/Qwen3-1.7B",
                                "Qwen/SAE-Res-Qwen3-1.7B-Base-W32K-L0_50",
                                allow_sibling=True, base_facts=FACTS_17B,
                                lineage="Qwen/Qwen3-1.7B-Base")
    assert verdict["mode"] == "sibling"
    assert verdict["base_model"] == "Qwen/Qwen3-1.7B-Base"


def test_mode_exact_refuse_un_config_contradictoire():
    """Un config.json qui contredit la fiche du modele est refuse."""
    contradictory = dict(SAE_17B, num_layers=24)
    with pytest.raises(ValueError):
        check_sae_pairing(contradictory, FACTS_17B, "Qwen/Qwen3-1.7B-Base",
                          "Qwen/SAE-Res-Qwen3-1.7B-Base-W32K-L0_50")
