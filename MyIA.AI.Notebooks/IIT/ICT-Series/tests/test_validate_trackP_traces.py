"""Tests de validation des traces J-Lens Track P (ICT-24, #5681). GPU-free.

Couvrent :
* le **positif** : les deux traces Track P committées (``trained`` et
  ``control``) passent le contrat de schéma complet ;
* les **négatifs** : les traces SAE et Track S sont refusées par l'organe ;
  des panneaux de forme `k` incohérente, des valeurs hors ordre et des ids
  hors vocabulaire sont refusés par le validateur ;
* le **témoin de différence** entre ``trained`` et ``control`` : les deux
  variantes se distinguent, et le contrôle d'identité (une trace comparée à
  elle-même) donne un écart nul.

Le test d'intégration du schéma des traces réelles remplace le ``skip`` que
portait ``tests/test_jlens_trackP_traces.py`` tant que les traces n'étaient
pas committées.
"""

import json
import os
import sys
from pathlib import Path

import numpy as np
import pytest

RACINE = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(RACINE))
sys.path.insert(0, str(RACINE / "scripts"))

from validate_trackP_traces import (  # noqa: E402
    TRACES_TRACK_P,
    main,
    temoin_difference,
    verifier_trace,
)

TRACES = [RACINE / nom for nom in TRACES_TRACK_P]


def _ecrire_fixture(chemin: Path, meta: dict, ids=None, vals=None, tokens=None) -> Path:
    """Ecrit un `.npz` minimal (panneau unique) portant le `meta` donne."""
    ids = np.zeros((2, 3), dtype=np.int32) if ids is None else ids
    vals = np.zeros((2, 3), dtype=np.float32) if vals is None else vals
    tokens = np.array(["a", "b"], dtype="<U8") if tokens is None else tokens
    np.savez(
        chemin,
        __meta__=np.array(json.dumps(meta, ensure_ascii=False)),
        persona_x__0__topk_ids=ids,
        persona_x__0__topk_vals=vals,
        persona_x__0__tokens=tokens,
    )
    return chemin


META_BASE = {
    "model": "Qwen/Qwen3.5-4B",
    "layer": 16,
    "k": 3,
    "d_model": 8,
    "d_sae": 100,
    "variant": "trained",
    "lens": "jacobian",
    "readout": "topk_token_logits (base unembedding -> topk k par position)",
    "d_sae_semantics": "vocab_size (topk_ids = token ids, base unembedding)",
    "lens_repo": "neuronpedia/jacobian-lens",
    "lens_fit_n": 417,
    "track": "P (persona via conditioning prompts, base model)",
    "persona_sets": ["persona_x"],
}


# --- positif ---------------------------------------------------------------- #

@pytest.mark.parametrize("trace", TRACES, ids=lambda p: p.name)
def test_trace_commitee_passe_le_contrat(trace):
    rapport = verifier_trace(trace)
    echecs = [c for c in rapport["controles"] if not c["ok"]]
    assert echecs == [], f"controles en echec : {echecs}"
    assert rapport["ok"] is True
    assert rapport["n_panneaux"] == 20  # 5 personas x 4 prompts
    assert rapport["n_positions"] > 0


@pytest.mark.parametrize("trace", TRACES, ids=lambda p: p.name)
def test_espace_lu_vocabulaire(trace):
    rapport = verifier_trace(trace)
    noms = {c["nom"] for c in rapport["controles"]}
    assert "espace_lu_vocabulaire" in noms
    meta = rapport["meta"]
    assert meta["d_sae"] == 248320  # taille du vocabulaire du modele de base
    assert "token" in meta["readout"].lower()


def test_cli_passe_sur_les_traces_commitees(capsys):
    codes = main([str(t) for t in TRACES])
    sortie = capsys.readouterr().out
    assert codes == 0, sortie
    assert "temoin de difference" in sortie


# --- negatifs --------------------------------------------------------------- #

def test_refus_trace_sae(tmp_path):
    meta = dict(META_BASE, lens="sae")
    trace = _ecrire_fixture(tmp_path / "sae.npz", meta)
    rapport = verifier_trace(trace)
    assert rapport["ok"] is False
    assert "sae" in rapport["erreur"].lower()


def test_refus_fixture_track_s(tmp_path):
    meta = dict(META_BASE, track="S (structure, 9B-Base)")
    trace = _ecrire_fixture(tmp_path / "track_s.npz", meta)
    rapport = verifier_trace(trace)
    assert rapport["ok"] is False
    assert "track s" in rapport["erreur"].lower()


def test_refus_panneau_incomplet(tmp_path):
    np.savez(
        tmp_path / "incomplet.npz",
        __meta__=np.array(json.dumps(META_BASE)),
        persona_x__0__tokens=np.array(["a", "b"], dtype="<U8"),
    )
    rapport = verifier_trace(tmp_path / "incomplet.npz")
    assert rapport["ok"] is False
    assert "incomplet" in rapport["erreur"].lower()


def test_refus_forme_incoherente_avec_k(tmp_path):
    ids = np.zeros((2, 2), dtype=np.int32)
    vals = np.zeros((2, 2), dtype=np.float32)
    trace = _ecrire_fixture(tmp_path / "k_incoherent.npz", META_BASE, ids=ids, vals=vals)

    rapport = verifier_trace(trace)
    controle = next(c for c in rapport["controles"] if c["nom"] == "forme_panneaux")
    assert controle["ok"] is False
    assert rapport["ok"] is False


def test_refus_vals_non_decroissantes(tmp_path):
    vals = np.array([[1.0, 2.0, 0.0], [3.0, 2.0, 1.0]], dtype=np.float32)
    trace = _ecrire_fixture(tmp_path / "vals_non_decroissantes.npz", META_BASE, vals=vals)

    rapport = verifier_trace(trace)
    controle = next(c for c in rapport["controles"] if c["nom"] == "vals_decroissantes")
    assert controle["ok"] is False
    assert rapport["ok"] is False


def test_refus_ids_hors_vocabulaire(tmp_path):
    ids = np.array([[0, 1, 100], [3, 4, 5]], dtype=np.int32)
    trace = _ecrire_fixture(tmp_path / "ids_hors_vocabulaire.npz", META_BASE, ids=ids)

    rapport = verifier_trace(trace)
    controle = next(c for c in rapport["controles"] if c["nom"] == "ids_dans_vocabulaire")
    assert controle["ok"] is False
    assert rapport["ok"] is False


# --- temoin de difference --------------------------------------------------- #

def test_controle_identite_ecart_nul():
    ecart = temoin_difference(TRACES[0], TRACES[0])
    assert ecart["positions"] > 0
    assert ecart["jaccard_moyen"] == pytest.approx(1.0)
    assert ecart["accord_top1"] == pytest.approx(1.0)


def test_trained_et_control_se_distinguent():
    ecart = temoin_difference(TRACES[0], TRACES[1])
    assert ecart["positions"] > 0
    assert ecart["jaccard_moyen"] < 1.0
    assert ecart["accord_top1"] < 1.0
