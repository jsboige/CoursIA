"""Controle joint des quinze variables entre QC-Py-Research-01 et main.py (#36433).

Reference  : les formules du carnet QC-Py-Research-01-Classification-Python.ipynb
             (cellules compute_rsi / compute_ema / compute_macd et assemblage des
             features), appliquees a une serie de clotures deterministe.
Sujet      : `compute_features` de main.py, importe depuis ce dossier.

Le controle verifie :
  1. a fenetre egale et a la meme date, les quinze variables sont egales a la
     precision machine (formules identiques) ;
  2. sur un historique plus long que la fenetre de main.py (260 clotures), l'ecart
     d'amorcage des EMA reste sous 5e-5 en relatif ;
  3. un modele absent ou illisible leve une erreur explicite au chargement.

Usage : python projects/ML-Classification/check_feature_parity.py
Code de sortie 0 si tous les controles passent, 1 sinon.
"""
from __future__ import annotations

import importlib.util
import sys
import types
from pathlib import Path

import numpy as np
import pandas as pd


def _load_main():
    """Importe main.py sans LEAN : AlgorithmImports est remplace par un module factice."""
    stub = types.ModuleType("AlgorithmImports")
    stub.__all__ = ["QCAlgorithm", "Resolution", "Slice", "BrokerageName", "AccountType", "RollingWindow"]
    stub.QCAlgorithm = object
    stub.Resolution = types.SimpleNamespace(Daily="Daily")
    stub.Slice = object
    stub.BrokerageName = types.SimpleNamespace(INTERACTIVE_BROKERS_BROKERAGE="IB")
    stub.AccountType = types.SimpleNamespace(MARGIN="MARGIN")
    stub.RollingWindow = list
    sys.modules["AlgorithmImports"] = stub
    path = Path(__file__).with_name("main.py")
    spec = importlib.util.spec_from_file_location("ml_classification_main", path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


# --- Reference : code du carnet (QC-Py-Research-01, cellules d'indicateurs et de features) ---

def compute_rsi(prices, period=14):
    delta = prices.diff()
    gain = (delta.where(delta > 0, 0)).rolling(window=period).mean()
    loss = (-delta.where(delta < 0, 0)).rolling(window=period).mean()
    rs = gain / loss
    return 100 - (100 / (1 + rs))


def compute_ema(prices, period):
    return prices.ewm(span=period, adjust=False).mean()


def compute_macd(prices, fast=12, slow=26, signal=9):
    ema_fast = compute_ema(prices, fast)
    ema_slow = compute_ema(prices, slow)
    macd_line = ema_fast - ema_slow
    macd_signal = macd_line.ewm(span=signal, adjust=False).mean()
    macd_histogram = macd_line - macd_signal
    return macd_line, macd_signal, macd_histogram


def notebook_features(closes):
    """Les quinze variables du carnet a la derniere date, dans l'ordre de feature_cols."""
    prices = pd.Series(np.asarray(closes, dtype=float))
    df = pd.DataFrame(index=prices.index)
    df['close'] = prices
    df['rsi_14'] = compute_rsi(prices, 14)
    df['ema_10'] = compute_ema(prices, 10)
    df['ema_20'] = compute_ema(prices, 20)
    df['ema_50'] = compute_ema(prices, 50)
    df['macd_line'], df['macd_signal'], df['macd_histogram'] = compute_macd(prices)
    df['returns_1d'] = prices.pct_change(1)
    df['returns_5d'] = prices.pct_change(5)
    df['returns_10d'] = prices.pct_change(10)
    df['price_ema10_ratio'] = prices / df['ema_10']
    df['price_ema20_ratio'] = prices / df['ema_20']
    df['price_ema50_ratio'] = prices / df['ema_50']
    df['volatility_10d'] = df['returns_1d'].rolling(10).std()
    df['volatility_20d'] = df['returns_1d'].rolling(20).std()
    feature_cols = [
        'rsi_14', 'ema_10', 'ema_20', 'ema_50',
        'macd_line', 'macd_signal', 'macd_histogram',
        'returns_1d', 'returns_5d', 'returns_10d',
        'price_ema10_ratio', 'price_ema20_ratio', 'price_ema50_ratio',
        'volatility_10d', 'volatility_20d',
    ]
    return df[feature_cols].iloc[-1].to_dict()


def synthetic_closes(n=520, seed=20270101):
    """Serie de clotures deterministe (marche aleatoire) : 520 seances."""
    rng = np.random.default_rng(seed)
    returns = rng.normal(0.0004, 0.011, n - 1)
    closes = 100.0 * np.concatenate([[1.0], np.cumprod(1.0 + returns)])
    return closes


class _FakeStore:
    def __init__(self, keys=None):
        self.keys = keys or {}

    def ContainsKey(self, key):
        return key in self.keys

    def ReadBytes(self, key):
        return self.keys.get(key)


def main() -> int:
    module = _load_main()
    closes = synthetic_closes()
    window = closes[-module.MLClassificationAlgorithm.WINDOW_SIZE:]
    cols = module.FEATURE_COLS
    ok = True

    # 1. Meme fenetre, meme date : egalite a la precision machine
    ref = notebook_features(window)
    got = module.compute_features(list(window))
    print("== 1. Meme fenetre (260 clotures), meme date ==")
    print(f"{'variable':22s} {'carnet':>18s} {'main.py':>18s} {'ecart relatif':>14s}")
    worst_a = 0.0
    for c in cols:
        rel = abs(got[c] - ref[c]) / max(abs(ref[c]), 1e-12)
        worst_a = max(worst_a, rel)
        print(f"{c:22s} {ref[c]:18.10f} {got[c]:18.10f} {rel:14.3e}")
    same = all(np.isclose(got[c], ref[c], rtol=1e-9, atol=1e-12) for c in cols)
    print(f"ecart relatif maximal : {worst_a:.3e} -> {'OK' if same else 'ECHEC'}")
    ok = ok and same

    # 2. Historique plus long (520) contre fenetre de main.py (260) : residu d'amorcage EMA
    full = notebook_features(closes)
    print("\n== 2. Carnet sur 520 clotures contre main.py sur les 260 dernieres ==")
    worst_b = 0.0
    for c in cols:
        rel = abs(got[c] - full[c]) / max(abs(full[c]), 1e-12)
        worst_b = max(worst_b, rel)
        flag = "  <-- residu d'amorcage" if rel > 1e-9 else ""
        print(f"{c:22s} {full[c]:18.10f} {got[c]:18.10f} {rel:14.3e}{flag}")
    conv = worst_b < 5e-5
    print(f"ecart relatif maximal : {worst_b:.3e} (seuil 5e-5) -> {'OK' if conv else 'ECHEC'}")
    ok = ok and conv

    # 3. Modele absent ou illisible : l'algorithme s'arrete avec un message clair
    print("\n== 3. Chargement du modele ==")
    alg = module.MLClassificationAlgorithm.__new__(module.MLClassificationAlgorithm)
    alg.Log = lambda msg: None
    for label, store in (
        ("cle absente", _FakeStore({})),
        ("octets illisibles", _FakeStore({module.MLClassificationAlgorithm.MODEL_KEY: b"pas un pickle"})),
    ):
        alg.ObjectStore = store
        try:
            alg.load_model()
            print(f"{label:20s} -> ECHEC (aucune erreur levee)")
            ok = False
        except RuntimeError as exc:
            print(f"{label:20s} -> RuntimeError: {exc}")
        except Exception as exc:  # autre exception = pas le message attendu
            print(f"{label:20s} -> ECHEC ({type(exc).__name__}: {exc})")
            ok = False

    print("\nRESULTAT :", "OK" if ok else "ECHEC")
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
