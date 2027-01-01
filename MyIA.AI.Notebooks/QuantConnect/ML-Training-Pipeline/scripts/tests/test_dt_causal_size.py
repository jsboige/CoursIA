"""Non-anticipation de l'evaluation du Decision Transformer a deux tetes (#36421).

Meme protocole que test_dt_causal_eval.py : deux series de prix et de
features identiques jusqu'a la ligne m, divergentes ensuite, passent par la
meme chaine d'evaluation. Une chaine causale rend les memes logits pour toute
decision dont aucune entree n'a change.

- ``dt_causal_size.dt_causal_decisions`` etend ``dt_causal_positions`` au
  modele a deux tetes : une decision (action et taille) par ligne k, dont
  aucune entree ne depend d'une donnee posterieure a la ligne k-2.
- ``rtg_rows`` porte la condition de fuite (temoin negatif) : un RTG realise
  transporte le futur, le calendrier fixe non.
- ``sweep_l6_dt_extension.run_single_combo`` garde aujourd'hui le chemin qui
  anticipe ; le test de son fold de test est marque ``xfail(strict=True)``
  jusqu'a ce que le balayage passe par le module (tranche 2, apres #36420).

Le modele n'est pas entraine : la causalite est une propriete de la chaine
(alignement des fenetres, RTG d'entree), pas des poids, et les logits
suffisent a la mesurer. ``sweep_l6_dt_extension`` passe par
``importlib.import_module``, comme test_tranche4_metrics.py.
"""

from __future__ import annotations

import importlib
import sys
from pathlib import Path

import numpy as np
import pandas as pd  # avant torch (crash Windows sinon)
import pytest

torch = pytest.importorskip("torch")

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))

from dt_causal_size import dt_causal_decisions, teacher_sizes  # noqa: E402
from train_rl_dt import DecisionTransformerModel  # noqa: E402
from validate_xrp_dt import dt_causal_positions, teacher_actions  # noqa: E402

W = 20
C = 20
N = 200
N_FEAT = 4
FIRST_K = W + C
RTG_PER_STEP = 0.002
COMMISSION = 0.001

# Sentinelles : W et C distincts separent les deux roles dans les lignes bougees.
SENT_W = 20
SENT_C = 10
SENT_M = 100

# Balayage : assez de lignes pour cinq folds et au moins dix predictions par fold.
N_RAW = 1200
N_FUTURE = 20


def _sweep():
    return importlib.import_module("sweep_l6_dt_extension")


class _Recorder(torch.nn.Module):
    """Delegue au modele et garde entrees et logits de chaque appel, dans l'ordre."""

    def __init__(self, model):
        super().__init__()
        self.model = model
        self.calls = []

    def forward(self, states, actions, sizes, rtg, attention_mask=None):
        action_logits, size_logits = self.model(
            states, actions, sizes, rtg, attention_mask=attention_mask
        )
        self.calls.append({
            "states": states.detach().cpu().numpy().copy(),
            "actions": actions.detach().cpu().numpy().copy(),
            "sizes": sizes.detach().cpu().numpy().copy(),
            "rtg": rtg.detach().cpu().numpy().copy(),
            "action_logits": action_logits.detach().cpu().numpy().copy(),
            "size_logits": size_logits.detach().cpu().numpy().copy(),
        })
        return action_logits, size_logits


class _Probe(torch.nn.Module):
    """Modele ecran : a chaque position, les logits lisent toute la fenetre passee.

    Somme cumulee des entrees de la ligne, comme un masque causal : le logit
    de la derniere position depend de chaque ligne de la fenetre. Chaque
    entree garde une echelle unitaire, pour qu'un petit ecart de RTG reste
    visible en float32.
    """

    def forward(self, states, actions, sizes, rtg, attention_mask=None):
        row = states.mean(dim=-1) + 0.1 * actions + 0.01 * sizes + rtg[..., 0]
        base = row.cumsum(dim=-1)
        zero = torch.zeros_like(base)
        return (torch.stack([zero, base, -base], dim=-1),
                torch.stack([zero, base / 2, -base / 2], dim=-1))


class _Const(torch.nn.Module):
    """Meme decision partout, quelle que soit l'entree."""

    def __init__(self, action: int, size: int):
        super().__init__()
        self.action, self.size = action, size

    def _one_hot(self, index, states):
        out = torch.zeros(*states.shape[:2], 3, device=states.device)
        out[..., index] = 1.0
        return out

    def forward(self, states, actions, sizes, rtg, attention_mask=None):
        return self._one_hot(self.action, states), self._one_hot(self.size, states)


class _ActionOnly(torch.nn.Module):
    """Adapte le modele a une tete du L4 au schema a deux tetes (taille ignoree)."""

    def __init__(self, single):
        super().__init__()
        self.single = single

    def forward(self, states, actions, sizes, rtg, attention_mask=None):
        logits = self.single(states, actions, rtg, attention_mask=attention_mask)
        return logits, torch.zeros_like(logits)


def _series(seed: int = 0):
    rng = np.random.default_rng(seed)
    prices = (100.0 * np.exp(np.cumsum(rng.normal(0.0, 0.02, N)))).astype(np.float32)
    feats = rng.normal(size=(N, N_FEAT)).astype(np.float32)
    return prices, feats


def _quiet_series(n: int = N):
    """Prix a momentum sous 1 % partout (professeur en attente) et features bruitees."""
    rng = np.random.default_rng(3)
    drift = np.cumsum(rng.uniform(-1e-4, 1e-4, n))
    prices = (100.0 * np.exp(drift)).astype(np.float32)
    feats = rng.normal(0.0, 1.0, (n, N_FEAT)).astype(np.float32)
    return prices, feats


def _diverge(prices, feats, m: int, seed: int = 1):
    """Copie identique jusqu'a la ligne m incluse, differente au-dela."""
    rng = np.random.default_rng(seed)
    p2, f2 = prices.copy(), feats.copy()
    p2[m + 1:] *= np.exp(rng.normal(0.0, 0.2, N - m - 1)).astype(np.float32)
    f2[m + 1:] += rng.normal(0.0, 3.0, (N - m - 1, N_FEAT)).astype(np.float32)
    return p2, f2


def _model():
    """Le vrai modele a deux tetes du balayage, non entraine."""
    torch.manual_seed(0)
    model = _sweep().DualHeadDecisionTransformer(
        state_dim=W * N_FEAT, d_model=32, nhead=4, num_layers=2, context_length=C
    )
    model.eval()
    return model


def _l4_model():
    torch.manual_seed(0)
    model = DecisionTransformerModel(state_dim=W * N_FEAT, d_model=32, nhead=4,
                                     num_layers=2, context_length=C)
    model.eval()
    return model


def _decide(model, prices, feats, **kwargs):
    return dt_causal_decisions(model, prices, feats, W, C, RTG_PER_STEP,
                               batch_size=64, device="cpu", **kwargs)


def _last_logits(rec):
    """[n_decisions, 2 tetes, 3 classes] : logits de la derniere position de chaque fenetre."""
    return np.stack(
        [np.concatenate([c[key][:, -1] for c in rec.calls])
         for key in ("action_logits", "size_logits")],
        axis=1,
    )


def _decision_logits(model, prices, feats, rtg_rows=None, window=W, context_length=C):
    """Logits (action, taille) de la decision de chaque ligne, nuls sans decision."""
    rec = _Recorder(model)
    dt_causal_decisions(rec, prices, feats, window, context_length, RTG_PER_STEP,
                        batch_size=64, device="cpu", rtg_rows=rtg_rows)
    logits = np.zeros((len(prices), 2, 3))
    if rec.calls:
        last = _last_logits(rec)
        first_k = window + context_length
        logits[first_k:first_k + len(last)] = last
    return logits


def _moved_rows(a, b, head=None):
    """Rang de ``a`` dont les logits different de ``b`` (une tete donnee, ou l'une des deux)."""
    if head is not None:
        a, b = a[:, head], b[:, head]
    return np.flatnonzero(np.any(a != b, axis=tuple(range(1, a.ndim))))


def _realized_rtg(prices, feats):
    """RTG realise du fold, ligne par ligne : ``rtg[t] = rewards[t] + rtg[t + 1]``."""
    trajs = _sweep().build_trajectories_with_size(
        prices, feats, window=W, context_length=C, commission=COMMISSION
    )
    rows = np.zeros(len(prices))
    rows[W:W + len(trajs["rtg"])] = trajs["rtg"].reshape(-1)
    return rows


def _ohlcv(n: int = N_RAW) -> pd.DataFrame:
    rng = np.random.default_rng(0)
    close = 100.0 * np.exp(np.cumsum(rng.normal(0.0, 0.01, n)))
    open_ = np.concatenate([close[:1], close[:-1]])
    spread = np.abs(rng.normal(0.0, 0.004, n)) * close
    return pd.DataFrame({
        "Open": open_, "High": np.maximum(open_, close) + spread,
        "Low": np.minimum(open_, close) - spread, "Close": close,
        "Volume": rng.uniform(1e6, 2e6, n),
    })


def _sweep_run(monkeypatch, raw):
    """``run_single_combo`` reelle, l'entrainement remplace par un modele ecran enregistreur."""
    sweep = _sweep()
    rec = _Recorder(_Probe())
    monkeypatch.setattr(sweep, "train_dual_head_dt", lambda *a, **k: {"model": rec})
    return sweep.run_single_combo("SPY", 0, raw, device="cpu"), rec


@pytest.fixture
def isolated_rng():
    """``run_single_combo`` reseed les generateurs globaux : les rendre au suivant."""
    np_state, torch_state = np.random.get_state(), torch.get_rng_state()
    yield
    np.random.set_state(np_state)
    torch.set_rng_state(torch_state)


# ---------------------------------------------------------------------------
# Non-anticipation de dt_causal_decisions
# ---------------------------------------------------------------------------


@pytest.mark.parametrize("m", [70, 120, 179])
def test_decisions_before_the_perturbation_are_unchanged(m):
    """Les series divergent apres la ligne m : la decision k ne lit rien apres k-2."""
    model = _model()
    prices, feats = _series()
    p2, f2 = _diverge(prices, feats, m)
    a = _decision_logits(model, prices, feats)
    b = _decision_logits(model, p2, f2)
    decided = slice(FIRST_K, m + 3)
    for head in (0, 1):
        np.testing.assert_array_equal(
            _moved_rows(a[decided], b[decided], head), np.array([], dtype=np.int64)
        )
    # Controle positif : la perturbation atteint bien la suite, sur chaque tete.
    later = slice(m + 3, N - 1)
    assert len(_moved_rows(a[later], b[later], head=0)) > 0
    assert len(_moved_rows(a[later], b[later], head=1)) > 0


@pytest.mark.parametrize("m", [70, 179])
def test_realized_rtg_moves_the_past_decisions(m):
    """Temoin negatif : le RTG realise transporte le futur ; sans lui, un vert ne prouve rien."""
    model = _model()
    prices, feats = _series()
    p2, f2 = _diverge(prices, feats, m)
    a = _decision_logits(model, prices, feats, rtg_rows=_realized_rtg(prices, feats))
    b = _decision_logits(model, p2, f2, rtg_rows=_realized_rtg(p2, f2))
    decided = slice(FIRST_K, m + 3)
    for head in (0, 1):
        # Rangs absolus : toute decision jusqu'a m + 2 bouge sur chaque tete.
        np.testing.assert_array_equal(
            FIRST_K + _moved_rows(a[decided], b[decided], head), np.arange(FIRST_K, m + 3)
        )


@pytest.mark.parametrize("channel", ["prices", "features"])
def test_only_the_decisions_that_read_the_changed_row_move(channel):
    """Sentinelle une ligne : les decisions bougees sont exactement celles qui la lisent."""
    prices, feats = _quiet_series()
    p2, f2 = prices.copy(), feats.copy()
    if channel == "prices":
        p2[SENT_M] *= 1.5
        # Un prix sert deux fois au professeur : numerateur a m+1, reference a m+W.
        np.testing.assert_array_equal(
            teacher_actions(prices, SENT_W), np.zeros(N, dtype=np.int64)
        )
        changed_labels = np.flatnonzero(
            teacher_actions(p2, SENT_W) != teacher_actions(prices, SENT_W)
        )
        np.testing.assert_array_equal(changed_labels, [SENT_M + 1, SENT_M + SENT_W])
        # Une ligne d'etiquette est lue par les C decisions qui la suivent.
        expected = np.concatenate([
            np.arange(SENT_M + 2, SENT_M + 2 + SENT_C),
            np.arange(SENT_M + SENT_W + 1, SENT_M + SENT_W + 1 + SENT_C),
        ])
    else:
        f2[SENT_M, 0] += 5.0
        # Une ligne de features sert aux W etats qui la ferment ; chacun se lit
        # dans les C fenetres qui le couvrent, d'ou W + C - 1 decisions.
        expected = np.arange(SENT_M + 2, SENT_M + 1 + SENT_W + SENT_C)
    a = _decision_logits(_Probe(), prices, feats, window=SENT_W, context_length=SENT_C)
    b = _decision_logits(_Probe(), p2, f2, window=SENT_W, context_length=SENT_C)
    assert len(expected) > 0
    np.testing.assert_array_equal(_moved_rows(a, b), expected)


def test_decisions_cover_the_lines_that_pilot_a_return():
    prices, feats = _series()
    actions, sizes, first_k = _decide(_Const(1, 2), prices, feats)
    assert first_k == FIRST_K
    expected = np.zeros(N, dtype=np.int64)
    expected[FIRST_K:N - 1] = 1  # la ligne N - 1 n'a aucun rendement a piloter
    np.testing.assert_array_equal(actions, expected)
    np.testing.assert_array_equal(sizes, expected * 2)


def test_series_too_short_for_one_window_decides_nothing():
    prices, feats = _series()
    rec = _Recorder(_Const(1, 2))
    actions, sizes, first_k = _decide(rec, prices[:30], feats[:30])
    assert first_k == FIRST_K
    assert not actions.any() and not sizes.any()
    assert rec.calls == []


def test_decisions_do_not_depend_on_batch_size():
    prices, feats = _series()
    ref = _decision_logits(_Probe(), prices, feats)[FIRST_K:FIRST_K + N - 1 - FIRST_K]
    for batch_size in (7, 1_000):
        rec = _Recorder(_Probe())
        dt_causal_decisions(rec, prices, feats, W, C, RTG_PER_STEP,
                            batch_size=batch_size, device="cpu")
        np.testing.assert_allclose(_last_logits(rec), ref, rtol=1e-5, atol=1e-6)


# ---------------------------------------------------------------------------
# Liens avec le balayage et avec le L4
# ---------------------------------------------------------------------------


def test_decisions_drive_the_return_of_their_line():
    """Dans la comptabilite du balayage, la decision k porte le rendement k -> k+1."""
    prices, feats = _series()
    actions, sizes, _ = _decide(_Const(1, 2), prices, feats)
    dt_rets = _sweep().simulate_dual_head_portfolio(prices, actions, sizes,
                                                    commission_bps=0.0)
    returns = np.diff(prices) / (prices[:-1] + 1e-8)
    assert not dt_rets[:FIRST_K + 1].any()
    np.testing.assert_allclose(dt_rets[FIRST_K + 1:], returns[FIRST_K:], rtol=1e-6)


def test_teacher_labels_match_the_sweep_trajectories():
    """Le professeur du module est celui du balayage : memes actions, memes tailles."""
    prices, feats = _series()
    trajs = _sweep().build_trajectories_with_size(
        prices, feats, window=W, context_length=C, commission=COMMISSION
    )
    n_traj = len(trajs["actions"])
    assert n_traj > 0
    assert set(np.unique(trajs["sizes"])) == {0, 1, 2}  # les trois classes y sont
    assert not teacher_sizes(prices, W)[:W].any()
    np.testing.assert_array_equal(
        trajs["actions"], teacher_actions(prices, W)[W:W + n_traj]
    )
    np.testing.assert_array_equal(
        trajs["sizes"], teacher_sizes(prices, W)[W:W + n_traj]
    )


@pytest.mark.parametrize("realized", [False, True])
def test_action_head_follows_the_l4_causal_path(realized):
    """Meme modele, meme entrees : la tete action repete ``dt_causal_positions``."""
    prices, feats = _series()
    rtg_rows = _realized_rtg(prices, feats) if realized else None
    expected, first_k = dt_causal_positions(
        _l4_model(), prices, feats, W, C, RTG_PER_STEP, batch_size=64, device="cpu",
        rtg_rows=rtg_rows,
    )
    actions, sizes, got_first_k = dt_causal_decisions(
        _ActionOnly(_l4_model()), prices, feats, W, C, RTG_PER_STEP, batch_size=64,
        device="cpu", rtg_rows=rtg_rows,
    )
    assert got_first_k == first_k == FIRST_K
    mapped = np.zeros(N - 1)
    mapped[FIRST_K:][actions[FIRST_K:N - 1] == 1] = 1.0
    mapped[FIRST_K:][actions[FIRST_K:N - 1] == 2] = -1.0
    assert np.unique(expected[FIRST_K:]).size >= 2  # le modele decide, sans quoi egalite vide
    np.testing.assert_array_equal(mapped, expected)
    assert not sizes.any()  # la tete taille reste muette sur ce schema a une tete


def test_rtg_rows_must_have_one_value_per_row():
    prices, feats = _series()
    with pytest.raises(ValueError, match="rtg_rows"):
        _decide(_Const(1, 2), prices, feats, rtg_rows=np.zeros(N - 1))


# ---------------------------------------------------------------------------
# Le chemin de test du balayage (tranche 2)
# ---------------------------------------------------------------------------


@pytest.mark.xfail(strict=True, raises=AssertionError, reason=(
    "run_single_combo nourrit encore le modele avec le RTG realise du fold de "
    "test ; le test passe quand le balayage evalue par dt_causal_decisions "
    "(tranche 2, apres la fusion de #36420)"))
def test_sweep_decisions_do_not_read_the_future_of_the_test_fold(
        monkeypatch, isolated_rng):
    """Par ``run_single_combo`` : une prediction au contexte inchange ne bouge pas.

    Les echecs de preparation levent ``RuntimeError`` : seul l'echec de la
    propriete compte comme echec attendu.
    """
    raw = _ohlcv()
    future = raw.copy()
    # Les dernieres lignes sont le futur du dernier fold de test : ni les folds
    # d'entrainement ni les quatre premiers folds de test ne les lisent.
    first = len(raw) - N_FUTURE
    shocks = np.random.default_rng(1).normal(0.0, 0.2, N_FUTURE)
    future.loc[first:, "Close"] = raw["Close"].iloc[first:].to_numpy() * np.exp(shocks)
    result_a, rec_a = _sweep_run(monkeypatch, raw)
    result_b, rec_b = _sweep_run(monkeypatch, future)
    for name, result, rec in (("A", result_a, rec_a), ("B", result_b, rec_b)):
        if "error" in result or result.get("n_folds") != 5 or len(rec.calls) != 5:
            raise RuntimeError(f"preparation : le run {name} n'a pas cinq folds : {result}")
    # Controle : les folds dont le test precede la perturbation sont identiques.
    for fold, (a, b) in enumerate(zip(rec_a.calls[:-1], rec_b.calls[:-1])):
        for key in a:
            if not np.array_equal(a[key], b[key]):
                raise RuntimeError(f"preparation : le fold {fold} lit la perturbation")
    a, b = rec_a.calls[-1], rec_b.calls[-1]  # dernier fold de test
    same_context = (
        (a["states"] == b["states"]).all(axis=(1, 2))
        & (a["actions"] == b["actions"]).all(axis=1)
        & (a["sizes"] == b["sizes"]).all(axis=1)
    )
    if same_context.sum() < 1:
        raise RuntimeError("preparation : aucune prediction au contexte conserve")
    moved = ((a["action_logits"][:, -1] != b["action_logits"][:, -1]).any(axis=1)
             | (a["size_logits"][:, -1] != b["size_logits"][:, -1]).any(axis=1))
    rtg_moved = (a["rtg"] != b["rtg"]).any(axis=(1, 2))
    assert not moved[same_context].any(), (
        f"{int(moved[same_context].sum())} predictions sur {int(same_context.sum())} "
        "ont un contexte identique entre les deux runs et des logits differents ; "
        f"{int((moved & rtg_moved)[same_context].sum())} ont un RTG d'entree qui a "
        "change : le chemin de test lit le futur du fold"
    )
