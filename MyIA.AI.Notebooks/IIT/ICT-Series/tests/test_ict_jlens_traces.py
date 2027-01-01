"""Tests de l'adaptateur de traces J-Lens (ICT-24, #5681 Track S). GPU-free.

Couvrent :
* le round-trip ``.npz`` -> :func:`ict.jlens_traces.load_traces` (sans pickle) ;
* le **garde-fou anti-melange** du tete-a-tete #5681 : une trace portant
  ``meta["lens"] == "sae"`` est REFUSEE, une trace ``"jacobian"`` ou sans champ
  ``lens`` est acceptee ;
* la selection differentielle reutilisee de :mod:`ict.sae_traces` (fonctions
  ``densify`` / ``differential_features`` / ``acts_topk_panels`` /
  ``binarize_quantile`` / ``states_from_panel``) tournent a l'identique ;
* **acceptance #2 de #5681** : le pipeline aval :mod:`ict.workspace` (batterie
  d'emergence Gate 22-23) tourne **inchange** sur des traces J-lens, via
  l'adaptateur -- un test end-to-end plante une ignition temporelle dans un
  prompt J-lens et verifie sa detection + le deroulement de la battery ;
* si les traces reelles J-lens etaient committes (extraction GPU2), un test
  d'integration verifierait leur schema (skip tant que la piste GPU2 de #5681
  n'est pas livree).
"""

import json
import os
import sys
from pathlib import Path

import numpy as np
import pytest

_SERIES = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, _SERIES)
# Les organes de ``scripts/`` s'importent entre eux par nom nu (ils tournent
# avec leur propre dossier dans sys.path) : les tests doivent reproduire ce
# contexte, sinon ``extract_jlens_traces`` echoue sur son import sibling.
sys.path.insert(0, os.path.join(_SERIES, "scripts"))

from ict import jlens_traces as jt
from ict import sae_traces as st
from ict import workspace
from ict.trace_contract import TraceContractError

D_JLENS = 2000          # dimension du J-space (nom de champ ``d_sae`` herite du schema commun)
K_TOPK = 50             # top-k des directions J gardees par token (troncature rang-k)
T = 120


# --------------------------------------------------------------------------- #
# Fixture : npz synthetique J-Lens avec structure differentielle plantee
# --------------------------------------------------------------------------- #
def _write_npz(path, meta_lens):
    """Deux jeux x deux prompts. Feature 7 active seulement dans le jeu A
    (differentielle), feature 2 partout (non differentielle). Le prompt
    (``setA``, 0) porte en plus une **ignition temporelle plantee** : sa seconde
    moitte est fortement concentree sur la feature 7 (Gini eleve)."""
    rng = np.random.default_rng(0)
    arrays = {}
    for set_name, planted, val in (("setA", 7, 5.0), ("setB", 13, 4.0)):
        for i in range(2):
            ids = rng.integers(20, D_JLENS, size=(T, K_TOPK)).astype(np.int32)
            vals = rng.uniform(0.05, 0.3, size=(T, K_TOPK)).astype(np.float16)
            ids[:, 0] = 2                      # ubiquitaire, non differentielle
            vals[:, 0] = 10.0
            ids[:, 1] = planted                # discriminante du jeu
            vals[:, 1] = val
            if set_name == "setA" and i == 0:
                # ignition temporelle : 2e moitie fortement concentree sur feat 7.
                # On neutralise col 1 (qui portait aussi feat 7 = planted setA) pour
                # eviter un doublon d'id dans le top-k (densify garde la derniere val).
                half = T // 2
                ids[half:, 0] = 7
                vals[half:, 0] = 8.0
                ids[half:, 1] = 1500            # id neutre hors du panel differentiel
                vals[half:, 1] = 0.05
                vals[half:, 2:] = 0.05          # ecrase le reste -> Gini ~ 1
            arrays[f"{set_name}__{i}__topk_ids"] = ids
            arrays[f"{set_name}__{i}__topk_vals"] = vals
            arrays[f"{set_name}__{i}__tokens"] = np.array(
                [f"tok{t}" for t in range(T)], dtype=str)
    meta = {"d_sae": D_JLENS, "k": K_TOPK, "layer": 16, "variant": "synthetic"}
    if meta_lens is not None:
        meta["lens"] = meta_lens
    arrays["__meta__"] = np.array(json.dumps(meta))
    np.savez_compressed(path, **arrays)


@pytest.fixture()
def jlens_npz(tmp_path):
    path = tmp_path / "jlens.npz"
    _write_npz(path, "jacobian")
    return path


# --------------------------------------------------------------------------- #
# Round-trip + garde-fou anti-melange (apport specifique de jlens_traces)
# --------------------------------------------------------------------------- #
def test_load_traces_roundtrip(jlens_npz):
    tr = jt.load_traces(jlens_npz)
    assert tr["meta"]["d_sae"] == D_JLENS
    assert tr["meta"]["lens"] == "jacobian"
    assert set(tr["prompts"]) == {("setA", 0), ("setA", 1), ("setB", 0), ("setB", 1)}
    e = tr["prompts"][("setA", 0)]
    assert e["ids"].shape == (T, K_TOPK) and e["ids"].dtype == np.int32
    assert e["vals"].shape == (T, K_TOPK) and e["vals"].dtype == np.float32
    assert e["tokens"].shape == (T,)


def test_load_traces_accepts_missing_lens(tmp_path):
    """Contrat v1 (#15476 acceptance #1) : un manifeste nu (sans
    ``instrument`` ni ``lens`` legacy ni champ inférable) est REFUSE — c'est
    la protection anti-melange. Avant le contrat, la rétro-compat chargeait
    le manifeste tel quel ; l'acceptance #1 a assume cette régression pour
    fermer la porte au melange silencieux.
    """
    path = tmp_path / "no_lens.npz"
    _write_npz(path, None)
    with pytest.raises(TraceContractError, match="Migration requise"):
        jt.load_traces(path)


def test_load_traces_rejects_sae_trace(tmp_path):
    """Garde-fou anti-melange #5681 : une trace SAE (lens='sae') est REFUSEE."""
    path = tmp_path / "sae_mislabelled.npz"
    _write_npz(path, "sae")
    with pytest.raises(ValueError, match="sae"):
        jt.load_traces(path)


def test_cross_loader_separation(jlens_npz):
    """Contrat v1 (#15476 acceptance #1) : une trace J-Lens (instrument='jlens')
    est REFUSEE par le chargeur SAE — c'est le mecanisme central anti-melange.
    L'inverse (trace SAE via J-Lens loader) reste couvert par
    test_load_traces_rejects_sae_trace."""
    with pytest.raises(TraceContractError, match="attendu='sae'"):
        st.load_traces(jlens_npz)


# --------------------------------------------------------------------------- #
# Fonctions d'aval reexportees de sae_traces (memes invariants)
# --------------------------------------------------------------------------- #
def test_differential_features_finds_planted(jlens_npz):
    tr = jt.load_traces(jlens_npz)
    top = set(jt.differential_features(tr, k=2).tolist())
    assert top == {7, 13}, top                  # plantees, pas l'ubiquitaire 2


def test_densify_and_panels(jlens_npz):
    tr = jt.load_traces(jlens_npz)
    e = tr["prompts"][("setB", 1)]
    feats = np.array([13, 2, D_JLENS + 500])   # plantee, ubiquitaire, hors-range
    dense = jt.densify(e["ids"], e["vals"], feats)
    assert dense.shape == (T, 3)
    assert np.allclose(dense[:, 0], e["vals"][:, 1])     # feat 13 en col 0
    assert np.all(dense[:, 2] == 0.0)                    # hors-range => jamais vue => 0
    feats = jt.differential_features(tr, k=4)
    panels = jt.acts_topk_panels(tr, feats)
    assert set(panels) == set(tr["prompts"])
    assert all(p.shape == (T, 4) for p in panels.values())


def test_binarize_states_guards():
    dense = np.zeros((10, 2), dtype=np.float32)
    dense[:5, 0] = [1, 2, 3, 4, 5]
    bits = jt.binarize_quantile(dense, q=0.5)
    assert bits[:, 1].sum() == 0                 # jamais active -> False
    with pytest.raises(ValueError):
        jt.binarize_quantile(dense, q=1.0)
    states = jt.states_from_panel(np.array([[0, 0], [1, 0], [0, 1]], dtype=bool))
    assert states.tolist() == [0, 1, 2]
    with pytest.raises(ValueError):
        jt.states_from_panel(np.zeros((3, 21), dtype=bool))


# --------------------------------------------------------------------------- #
# ACCEPTANCE #2 : workspace.py tourne inchangé sur les traces J-lens
# --------------------------------------------------------------------------- #
def test_workspace_pipeline_runs_on_jlens_traces(jlens_npz):
    """End-to-end : traces J-Lens -> adaptateur -> batterie workspace (Gate 22-23).

    Prouve l'acceptance #2 de #5681 : :mod:`ict.workspace` consomme les traces
    J-Lens via l'adaptateur SANS modification. L'ignition temporelle plantee
    dans le prompt (``setA``, 0) doit etre detectee (preuve qualitative non
    triviale : le pipeline fonctionne sur J-Lens, pas juste qu'il s'execute).
    """
    tr = jt.load_traces(jlens_npz)
    feats = jt.differential_features(tr, k=12)           # feature 7 ressortira
    assert 7 in set(feats.tolist())                      # precond : l'ignition est dans le panel
    panels = jt.acts_topk_panels(tr, feats)
    acts = panels[("setA", 0)]                           # (T, 12) : le prompt a ignition plantee

    # Gate 23 (signal brut) : concentration par pas -> l'ignition plantee cree un saut
    conc = workspace.concentration_series(acts, metric="gini")
    assert conc.shape == (T,)
    half = T // 2
    assert conc[half:].mean() > conc[:half].mean()       # la 2e moitie est plus concentree

    # Detection d'ignitions (lecture Dehaene temporelle)
    events = workspace.ignition_events(conc, threshold=0.5, persistence=5)
    assert len(events) >= 1                              # l'ignition plantee est detectee
    assert all(e["center"] >= half - 5 for e in events)  # ... dans la 2e moitie

    # Gate 22+23 : discretisation -> batterie event-triggered (reutilise synthesis)
    bits = jt.binarize_quantile(acts, q=0.7)
    states = jt.states_from_panel(bits)
    rng = np.random.default_rng(0)
    battery = workspace.event_triggered_battery(
        states, [e["center"] for e in events], window=15,
        rng=rng, n_shuffles=10, n_neutral=len(events),
    )
    # structure de retour attendue (cf. workspace.event_triggered_battery docstring)
    assert battery["n_events"] == len(events)
    assert "contrast" in battery
    assert -1e-9 <= battery["ec_gain_event"]              # gain real, signe honnete
    assert isinstance(battery["fraction_credited_events"], float)


# --------------------------------------------------------------------------- #
# Fidelite multi-taille : contrat calib_jlens_*.npz (#8236)
# --------------------------------------------------------------------------- #
CALIBRATION_SETS = {"code_python", "prose_fr", "dialogue", "math", "narrative_en"}
CALIBRATION_META = {
    "meta_model", "meta_layers", "meta_n_fit",
    "meta_max_seq_len", "meta_skip_first", "meta_n_eval",
}
# Provenance optionnelle du lens consomme (mode --lens-repo, 9B #8236) :
# presente seulement quand la calib part d'un lens publie. sha256 tronque
# a 16 hex minuscules ; provenance = source ASCII imprimable.
CALIBRATION_META_OPTIONAL = {"meta_lens_sha256", "meta_provenance", "meta_quantization"}


def _assert_calib_jlens_schema(path: Path) -> None:
    """Valide le format compact produit par extract_jlens_fidelity.py."""
    with np.load(path, allow_pickle=False) as trace:
        assert CALIBRATION_META <= set(trace.files)
        model = "".join(chr(int(code)) for code in trace["meta_model"])
        layers = trace["meta_layers"]
        n_fit = trace["meta_n_fit"]
        max_seq_len = trace["meta_max_seq_len"]
        skip_first = trace["meta_skip_first"]
        n_eval = trace["meta_n_eval"]
        assert model.startswith("Qwen/")
        assert layers.ndim == 1 and layers.size == 2
        assert n_fit.shape == (1,) and int(n_fit[0]) > 0
        assert max_seq_len.shape == (1,) and int(max_seq_len[0]) == 128
        assert skip_first.shape == (1,) and int(skip_first[0]) == 16
        assert n_eval.shape == (len(CALIBRATION_SETS),)
        assert np.all(n_eval == 4)
        if "meta_lens_sha256" in trace.files:
            sha = "".join(chr(int(code)) for code in trace["meta_lens_sha256"])
            assert len(sha) == 16 and all(c in "0123456789abcdef" for c in sha)
        if "meta_provenance" in trace.files:
            provenance = "".join(chr(int(code)) for code in trace["meta_provenance"])
            assert provenance and provenance.isprintable()

        metric_keys = set(trace.files) - CALIBRATION_META - CALIBRATION_META_OPTIONAL
        expected = {
            f"{set_name}__{int(layer)}"
            for set_name in CALIBRATION_SETS
            for layer in layers
        }
        assert metric_keys == expected
        for key in metric_keys:
            overlap10, rel_l2, kl = trace[key]
            assert trace[key].shape == (3,)
            assert np.isfinite(trace[key]).all()
            assert 0.0 <= overlap10 <= 1.0
            assert rel_l2 >= 0.0
            assert kl >= -1e-6  # tolerance aux arrondis de log_softmax


def test_calib_jlens_schema_roundtrip(tmp_path):
    path = tmp_path / "calib_jlens_synthetic.npz"
    layers = np.array([7, 14], dtype=np.int64)
    arrays = {
        f"{set_name}__{int(layer)}": np.array([0.5, 0.25, 0.1])
        for set_name in CALIBRATION_SETS
        for layer in layers
    }
    arrays.update({
        "meta_model": np.array([ord(c) for c in "Qwen/synthetic"], dtype=np.int16),
        "meta_layers": layers,
        "meta_n_fit": np.array([3], dtype=np.int64),
        "meta_max_seq_len": np.array([128], dtype=np.int64),
        "meta_skip_first": np.array([16], dtype=np.int64),
        "meta_n_eval": np.full(len(CALIBRATION_SETS), 4, dtype=np.int64),
    })
    np.savez_compressed(path, **arrays)
    _assert_calib_jlens_schema(path)


@pytest.mark.parametrize(
    "path",
    sorted((Path(__file__).parent.parent / "traces").glob("calib_jlens_*.npz")),
    ids=lambda path: path.stem,
)
def test_real_calib_jlens_traces_schema(path):
    _assert_calib_jlens_schema(path)


# --------------------------------------------------------------------------- #
# Integration : schema des traces reelles J-lens (si jamais committes)
# --------------------------------------------------------------------------- #
REAL = Path(__file__).parent.parent / "traces"

def test_load_fit_stats_requires_provenance(tmp_path):
    from scripts.extract_jlens_fidelity import load_fit_stats

    with pytest.raises(FileNotFoundError, match="provenance modele"):
        load_fit_stats(tmp_path / "missing.json")
    path = tmp_path / "fit_stats.json"
    path.write_text(json.dumps({"model": "Qwen/synthetic"}))
    assert load_fit_stats(path)["model"] == "Qwen/synthetic"


def test_sha256_file_tracks_lens_identity(tmp_path):
    from scripts.extract_jlens_fidelity import sha256_file

    path = tmp_path / "lens.pt"
    path.write_bytes(b"lens-a")
    digest_a = sha256_file(path)
    path.write_bytes(b"lens-b")
    assert sha256_file(path) != digest_a


def test_validate_fit_model_accepts_match():
    from scripts.extract_jlens_fidelity import validate_fit_model

    validate_fit_model(
        {"model": "Qwen/Qwen3-1.7B-Base"},
        "Qwen/Qwen3-1.7B-Base",
        "qwen3-1-7b",
    )


def test_validate_fit_model_rejects_missing_model_field():
    from scripts.extract_jlens_fidelity import validate_fit_model

    with pytest.raises(ValueError, match="pas de modele attribue"):
        validate_fit_model({}, "Qwen/Qwen3-1.7B-Base", "qwen3-1-7b")


def test_validate_fit_model_rejects_mismatch():
    from scripts.extract_jlens_fidelity import validate_fit_model

    with pytest.raises(ValueError, match="Qwen3.5-2B-Base"):
        validate_fit_model(
            {"model": "Qwen/Qwen3-1.7B-Base"},
            "Qwen/Qwen3.5-2B-Base",
            "qwen3-1-7b",
        )


def test_prompt_metrics_identity_and_shift():
    """Les trois métriques ont les bornes attendues sur un cas connu."""
    from scripts.extract_jlens_fidelity import prompt_metrics

    torch = pytest.importorskip("torch")
    model_logits = torch.tensor([
        [6.0, 5.0, 4.0, 3.0, 2.0, 1.0],
        [1.0, 2.0, 3.0, 4.0, 5.0, 6.0],
    ])
    identical = prompt_metrics(model_logits, model_logits, k=3)
    assert identical["overlap10"] == pytest.approx(1.0)
    assert identical["rel_l2"] == pytest.approx(0.0)
    assert identical["kl"] == pytest.approx(0.0, abs=1e-7)

    shifted_logits = torch.flip(model_logits, dims=[-1])
    shifted = prompt_metrics(shifted_logits, model_logits, k=3)
    assert shifted["overlap10"] == pytest.approx(0.0)
    assert shifted["rel_l2"] > 0.0
    assert shifted["kl"] > 0.0


@pytest.mark.parametrize("variant", ["trained", "control"])
def test_real_jlens_traces_schema(variant):
    path = REAL / f"ict24_jlens_layer16_{variant}.npz"
    if not path.exists():
        pytest.skip("traces J-Lens reelles absentes (extraction GPU2 de #5681 non livree)")
    tr = jt.load_traces(path)
    assert tr["meta"]["lens"] == "jacobian"
    assert tr["meta"]["k"] == K_TOPK and tr["meta"]["d_sae"] > 0
    assert len(tr["prompts"]) >= 20                      # >=5 jeux x 4 prompts
    for e in tr["prompts"].values():
        assert e["ids"].shape[1] == K_TOPK


def test_extract_jlens_readout_skips_unfitted_positions_and_aligns_tokens():
    """Les positions et les tokens restent alignés, y compris au seuil de 17."""
    torch = pytest.importorskip("torch")
    from scripts.extract_jlens_traces import jlens_readout_topk

    class Tokenizer:
        def __init__(self, length):
            self.length = length

        def __call__(self, text, return_tensors):
            return {"input_ids": torch.arange(self.length).unsqueeze(0)}

        def convert_ids_to_tokens(self, ids):
            return [str(i) for i in ids]

    class Lens:
        def apply(self, model, text, positions):
            self.positions = positions
            logits = torch.tensor([[float(p), float(p + 1)] for p in positions])
            return {3: logits}, None, torch.arange(positions[-1] + 1).unsqueeze(0)

    for length in (17, 20, 530):
        lens = Lens()
        ids, vals, tokens, count = jlens_readout_topk(lens, None, Tokenizer(length), "x", 3, 1)
        end = min(length, 512)
        assert lens.positions == list(range(16, end))
        assert tokens == [str(i) for i in range(16, end)]
        assert ids.shape == vals.shape == (end - 16, 1)
        assert count == len(tokens)
    with pytest.raises(ValueError, match="trop courte"):
        jlens_readout_topk(Lens(), None, Tokenizer(16), "x", 3, 1)

    class WrongTokenizer(Tokenizer):
        def __call__(self, text, return_tensors):
            return {"input_ids": torch.arange(self.length).unsqueeze(0) + 1}

    with pytest.raises(ValueError, match="tokenisation"):
        jlens_readout_topk(Lens(), None, WrongTokenizer(20), "x", 3, 1)


def test_extract_jlens_device_cpu_is_explicit():
    """Le mode cpu ne touche aucun GPU, et la RAM annoncee est une mesure.

    ``os.sysconf`` n'existe pas sous Windows : la premiere version du mode cpu
    affichait « RAM totale 0.0 GiB », c'est-a-dire une machine sans memoire.
    Le test epingle la mesure, pas seulement le type du device.
    """
    # L'organe importe torch au niveau module ; le job CI « ICT tests/ » ne
    # l'installe pas, d'ou le skip explicite plutot qu'un ImportError.
    pytest.importorskip("torch")
    from scripts.extract_jlens_traces import resolve_device, total_ram_gib

    assert resolve_device("cpu").type == "cpu"
    assert total_ram_gib() > 0.0


def test_extract_jlens_refuses_cross_attributed_lens(tmp_path):
    """Une lentille publiee dont le nom n'encode pas le modele est refusee.

    Meme exigence que ``load_published_lens`` de l'organe de fidelite : le nom
    de fichier est la seule attribution disponible cote publie.
    """
    pytest.importorskip("torch")
    from scripts.extract_jlens_traces import load_published_lens_file

    path = tmp_path / "Qwen3-8B_jacobian_lens.pt"
    path.write_bytes(b"pas-une-lentille")
    with pytest.raises(ValueError, match="attribution croisee"):
        load_published_lens_file(str(path), "Qwen/Qwen3-14B")
