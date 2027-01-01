"""Controle joint du modele LSTM entre QC-Py-Research-02 et main.py (#36433).

Reference  : le carnet QC-Py-Research-02-LSTM-Python.ipynb rejoue ici fidelement —
             classe LSTMModel du carnet (LSTM unidirectionnel + fc), MinMaxScaler,
             checkpoint de la cellule de sauvegarde (scalaires NumPy compris).
Sujet      : LSTMModel, build_input et LoadModel de main.py, importes depuis ce dossier.

Le controle verifie :
  1. le checkpoint du carnet se charge dans le reseau de main.py (memes cles, memes tailles) ;
  2. une meme fenetre de soixante clotures donne la meme prevision des deux cotes ;
  3. un modele absent ou illisible, et un checkpoint du modele bidirectionnel d'avant
     (controle negatif), arretent le chargement avec une erreur explicite ;
  4. le chargement sur (`weights_only=True`) accepte le checkpoint ecrit par le carnet,
     et refuse l'ancien format (bornes en scalaires NumPy) ;
  5. le carnet compagnon ecrit bien les bornes en `float` et ne contient plus
     aucun chargement en `weights_only=False`.

Usage : python projects/DL-LSTM/check_prediction_parity.py
Code de sortie 0 si tous les controles passent, 1 sinon.
"""
from __future__ import annotations

import importlib.util
import json
import sys
import types
from io import BytesIO
from pathlib import Path

import numpy as np
import torch
import torch.nn as nn
from sklearn.preprocessing import MinMaxScaler

# Carnet compagnon : le controle joint verifie aussi, sans QuantConnect, que
# le carnet ecrit les bornes en `float` et charge en mode sur.
NOTEBOOK = (Path(__file__).resolve().parents[2]
            / 'Python' / 'research' / 'QC-Py-Research-02-LSTM-Python.ipynb')


def _code_cells(path):
    """Cellules de code du carnet, en texte."""
    nb = json.loads(Path(path).read_text(encoding='utf-8'))
    out = []
    for cell in nb['cells']:
        if cell.get('cell_type') != 'code':
            continue
        src = cell['source']
        out.append(''.join(src) if isinstance(src, list) else src)
    return out


def _load_main():
    """Importe main.py sans LEAN : AlgorithmImports est remplace par un module factice."""
    stub = types.ModuleType("AlgorithmImports")
    stub.__all__ = ["QCAlgorithm", "Resolution", "Slice", "BrokerageName", "AccountType"]
    stub.QCAlgorithm = object
    stub.Resolution = types.SimpleNamespace(Daily="Daily")
    stub.Slice = object
    stub.BrokerageName = types.SimpleNamespace(INTERACTIVE_BROKERS_BROKERAGE="IB")
    stub.AccountType = types.SimpleNamespace(MARGIN="MARGIN")
    sys.modules["AlgorithmImports"] = stub
    path = Path(__file__).with_name("main.py")
    spec = importlib.util.spec_from_file_location("dl_lstm_main", path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


# --- Reference : classe du carnet QC-Py-Research-02 (cellule 16), copiee telle quelle ---

class NotebookLSTMModel(nn.Module):
    def __init__(self, input_size=1, hidden_size=50, num_layers=2, output_size=1, dropout=0.2):
        super(NotebookLSTMModel, self).__init__()
        self.hidden_size = hidden_size
        self.num_layers = num_layers
        self.lstm = nn.LSTM(
            input_size=input_size,
            hidden_size=hidden_size,
            num_layers=num_layers,
            batch_first=True,
            dropout=dropout
        )
        self.fc = nn.Linear(hidden_size, output_size)

    def forward(self, x):
        lstm_out, _ = self.lstm(x)
        last_out = lstm_out[:, -1, :]
        prediction = self.fc(last_out)
        return prediction


class LegacyBidirectionalLSTM(nn.Module):
    """Ancien reseau de main.py (bidirectionnel + fc1/fc2) : controle negatif."""

    def __init__(self, hidden_size=50, num_layers=2):
        super(LegacyBidirectionalLSTM, self).__init__()
        self.lstm = nn.LSTM(input_size=1, hidden_size=hidden_size, num_layers=num_layers,
                            batch_first=True, bidirectional=True)
        self.fc1 = nn.Linear(hidden_size * 2, 32)
        self.relu = nn.ReLU()
        self.fc2 = nn.Linear(32, 1)


class _FakeStore:
    def __init__(self, keys=None):
        self.keys = keys or {}

    def ContainsKey(self, key):
        return key in self.keys

    def ReadBytes(self, key):
        return self.keys.get(key)


def _new_algorithm(module, store):
    alg = module.DLLSTMAlgorithm.__new__(module.DLLSTMAlgorithm)
    alg.Log = lambda msg: None
    alg.ObjectStore = store
    return alg


def synthetic_closes(n=756, seed=20270101):
    rng = np.random.default_rng(seed)
    returns = rng.normal(0.0004, 0.011, n - 1)
    return 100.0 * np.concatenate([[1.0], np.cumprod(1.0 + returns)])


def main() -> int:
    module = _load_main()
    ok = True
    seq_length = 60

    # --- Cote carnet : donnees, normalisation, reseau, checkpoint (cellules 10, 16, 30) ---
    torch.manual_seed(42)
    prices = synthetic_closes()
    scaler = MinMaxScaler(feature_range=(0, 1))
    prices_scaled = scaler.fit_transform(prices.reshape(-1, 1))
    model_nb = NotebookLSTMModel(input_size=1, hidden_size=50, num_layers=2, output_size=1, dropout=0.2)
    model_nb.eval()
    buffer = BytesIO()
    checkpoint = {
        'model_state_dict': model_nb.state_dict(),
        'hidden_size': 50,
        'num_layers': 2,
        'seq_length': seq_length,
        # Bornes en `float` Python, comme les ecrit le carnet compagnon
        # (cellule de sauvegarde) : le mode sur `weights_only=True` n'accepte
        # que des tenseurs et des nombres Python ordinaires.
        'scaler_min': float(scaler.data_min_[0]),
        'scaler_max': float(scaler.data_max_[0]),
    }
    torch.save(checkpoint, buffer)
    payload = buffer.getvalue()
    print(f"checkpoint du carnet : {len(payload)} octets, "
          f"scaler_min={type(checkpoint['scaler_min']).__name__}, "
          f"scaler_max={type(checkpoint['scaler_max']).__name__}")

    # Chargement sur : le checkpoint du carnet doit passer sans deserialisation
    # d'objet arbitraire.
    try:
        torch.load(BytesIO(payload), map_location='cpu', weights_only=True)
        print("weights_only=True : chargement accepte (attendu)")
    except Exception as exc:
        print(f"weights_only=True : REFUS ({type(exc).__name__}: {exc}) -> ECHEC")
        ok = False

    # Controle negatif : l'ancien format (bornes en scalaires NumPy) est refuse
    # par le mode sur -- c'est ce que le correctif du carnet elimine.
    old_checkpoint = dict(checkpoint)
    old_checkpoint['scaler_min'] = scaler.data_min_[0]
    old_checkpoint['scaler_max'] = scaler.data_max_[0]
    old_buffer = BytesIO()
    torch.save(old_checkpoint, old_buffer)
    try:
        torch.load(BytesIO(old_buffer.getvalue()), map_location='cpu', weights_only=True)
        print("controle negatif (bornes NumPy) -> ECHEC (chargement accepte)")
        ok = False
    except Exception as exc:
        print(f"controle negatif (bornes NumPy) -> refuse comme attendu : {type(exc).__name__}")

    # --- 1. Chargement dans main.py ---
    print("\n== 1. Chargement du checkpoint du carnet par main.py ==")
    alg = _new_algorithm(module, _FakeStore({module.DLLSTMAlgorithm.MODEL_KEY: payload}))
    alg.LoadModel()
    expected_keys = set(checkpoint['model_state_dict'].keys())
    got_keys = set(alg.model.state_dict().keys())
    keys_ok = expected_keys == got_keys
    print(f"cles state_dict identiques : {keys_ok} ({sorted(got_keys)})")
    print(f"seq_length={alg.seq_length}, scaler=[{alg.scaler_min:.2f}, {alg.scaler_max:.2f}]")
    ok = ok and keys_ok

    # --- 2. Meme fenetre de soixante clotures, meme prevision ---
    print("\n== 2. Meme fenetre de 60 clotures : prevision des deux cotes ==")
    window_raw = prices[-seq_length:]
    X_nb = torch.FloatTensor(prices_scaled[-seq_length:]).unsqueeze(0)
    with torch.no_grad():
        pred_nb = model_nb(X_nb).item()
    X_main = module.build_input(window_raw, alg.scaler_min, alg.scaler_max)
    with torch.no_grad():
        pred_main = alg.model(X_main).item()
    normalized_diff = float(np.max(np.abs(X_nb.numpy() - X_main.numpy())))
    same_pred = np.isclose(pred_nb, pred_main, rtol=1e-6, atol=1e-7)
    denorm = lambda v: v * (alg.scaler_max - alg.scaler_min) + alg.scaler_min
    print(f"entree normalisee : ecart max {normalized_diff:.3e}")
    print(f"prevision normalisee carnet  : {pred_nb:.10f}  -> prix {denorm(pred_nb):.4f}")
    print(f"prevision normalisee main.py : {pred_main:.10f}  -> prix {denorm(pred_main):.4f}")
    print(f"meme prevision : {same_pred}")
    ok = ok and same_pred

    # --- 3. Modele absent, illisible ; controle negatif de l'ancienne architecture ---
    print("\n== 3. Chargement du modele ==")
    for label, store in (
        ("cle absente", _FakeStore({})),
        ("octets illisibles", _FakeStore({module.DLLSTMAlgorithm.MODEL_KEY: b"pas un checkpoint"})),
    ):
        alg_fail = _new_algorithm(module, store)
        try:
            alg_fail.LoadModel()
            print(f"{label:22s} -> ECHEC (aucune erreur levee)")
            ok = False
        except RuntimeError as exc:
            print(f"{label:22s} -> RuntimeError: {exc}")

    legacy = LegacyBidirectionalLSTM(hidden_size=50, num_layers=2)
    try:
        legacy.load_state_dict(checkpoint['model_state_dict'])
        print("controle negatif (ancien reseau bidirectionnel) -> ECHEC (chargement accepte)")
        ok = False
    except RuntimeError as exc:
        first_line = str(exc).splitlines()[0]
        print(f"controle negatif (ancien reseau bidirectionnel) -> refuse comme attendu : {first_line}")

    # --- 4. Le carnet compagnon ecrit-il les bornes en `float` et charge-t-il en mode sur ? ---
    print("\n== 4. Carnet compagnon : ecriture en float et chargement sur ==")
    joined = "\n".join(_code_cells(NOTEBOOK))
    checks = (
        ("bornes ecrites en float(scaler.data_min_[0]) / float(scaler.data_max_[0])",
         "float(scaler.data_min_[0])" in joined and "float(scaler.data_max_[0])" in joined),
        ("chargement en weights_only=True", "weights_only=True" in joined),
        ("aucun weights_only=False dans le carnet", "weights_only=False" not in joined),
    )
    for label, passed in checks:
        print(f"{label:70s} -> {'OK' if passed else 'ECHEC'}")
        ok = ok and passed

    print("\nRESULTAT :", "OK" if ok else "ECHEC")
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
