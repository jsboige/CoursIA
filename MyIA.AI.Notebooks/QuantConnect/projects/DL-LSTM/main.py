#region imports
from AlgorithmImports import *
#endregion

import torch
import torch.nn as nn
import numpy as np
from io import BytesIO


class LSTMModel(nn.Module):
    """
    Modele LSTM pour la prediction de prix.

    Architecture identique a celle enregistree par QC-Py-Research-02-LSTM-Python.ipynb :
    - Input: sequence de prix normalises (seq_length, 1)
    - Hidden: 2 couches LSTM unidirectionnelles de 50 unites (dropout 0.2 entre couches)
    - Output: couche lineaire `fc` (50 -> 1), prix predit normalise

    Les cles du state_dict sont donc `lstm.*` et `fc.*` ; un modele bidirectionnel
    ou muni de fc1/fc2 ne peut pas y etre charge.
    """

    def __init__(self, hidden_size=50, num_layers=2, dropout=0.2):
        super(LSTMModel, self).__init__()
        self.hidden_size = hidden_size
        self.num_layers = num_layers

        self.lstm = nn.LSTM(
            input_size=1,
            hidden_size=hidden_size,
            num_layers=num_layers,
            batch_first=True,
            dropout=dropout
        )
        self.fc = nn.Linear(hidden_size, 1)

    def forward(self, x):
        # x shape: (batch, seq_length, 1)
        lstm_out, _ = self.lstm(x)
        last_out = lstm_out[:, -1, :]
        return self.fc(last_out)


def build_input(recent_prices, scaler_min, scaler_max):
    """Normalise une fenetre de clotures et la met en forme (1, seq_length, 1).

    Meme transformation que le carnet : (prix - min) / (max - min), bornes de
    l'apprentissage enregistrees dans le checkpoint.
    """
    recent = np.asarray(recent_prices, dtype=float)
    normalized = (recent - scaler_min) / (scaler_max - scaler_min)
    return torch.FloatTensor(normalized).unsqueeze(0).unsqueeze(2)


class DLLSTMAlgorithm(QCAlgorithm):
    """
    Algorithme de trading utilisant un modele LSTM charge depuis ObjectStore.

    Workflow:
    1. Entrainer le modele dans QC-Py-Research-02-LSTM-Python.ipynb
    2. Sauvegarder dans ObjectStore via qb.object_store.save_bytes('lstm_spy_model', ...)
    3. Charger dans cet algorithme et utiliser pour les predictions

    Le modele predit le prix du lendemain a partir d'une sequence de prix.
    """

    # Cle ObjectStore
    MODEL_KEY = "lstm_spy_model"

    # Parametres de trading
    SYMBOL = "SPY"
    PREDICTION_THRESHOLD_LONG = 0.01   # +1% pour acheter
    PREDICTION_THRESHOLD_SHORT = -0.01  # -1% pour liquider
    POSITION_SIZE = 1.0

    def Initialize(self):
        """Initialisation de l'algorithme."""
        # Fenetre posterieure a l'apprentissage : QC-Py-Research-02 charge
        # 2023-06-05 -> 2026-06-09 (556 sequences d'entrainement, cibles jusqu'a
        # fin 2025 ; 140 sequences de test jusqu'au 2026-06-09). Le quantbook du
        # projet apprend sur 2015 -> 2026-01-01.
        # Fenetre du checkpoint `lstm_spy_model` (regenere par le trainer Cloud,
        # qui demande 756 barres journalieres dans Initialize, depart au
        # 2026-06-10) : une sonde qui rejoue cette demande lit 756 barres du
        # 2023-06-05 au 2026-06-09 -- la derniere est la veille du premier jour
        # negocie. Ce que la sonde observe, c'est son propre rejeu : le run du
        # trainer qui a ecrit le checkpoint n'a pas ete observe. Le
        # rapprochement entre les deux repose sur l'egalite des bornes
        # scaler_min / scaler_max du checkpoint avec les extremes de cette
        # fenetre (mesure du 2027-01-01 ; voir la section "Borne temporelle de
        # l'apprentissage" du README) -- c'est une inference, pas une
        # observation. Les dates posees ci-dessous sont celles du rejeu de la
        # sonde : dans ce rejeu, le backtest commence apres ces trois
        # historiques. Le run du trainer n'ayant pas ete observe, la position
        # reelle du debut de backtest du trainer reste une inference.
        self.SetStartDate(2026, 6, 10)
        self.SetEndDate(2027, 1, 1)
        self.SetCash(100000)
        self.SetBrokerageModel(BrokerageName.INTERACTIVE_BROKERS_BROKERAGE, AccountType.MARGIN)

        # Ajouter le symbole
        self.symbol = self.AddEquity(self.SYMBOL, Resolution.Daily).Symbol

        # Valeurs par defaut, remplacees par le contenu du checkpoint
        self.model = None
        self.seq_length = 60
        self.scaler_min = 0.0
        self.scaler_max = 1.0

        # Charge le modele ; leve RuntimeError si absent ou illisible
        self.LoadModel()

        # Historique des prix, rempli pendant l'echauffement
        self.price_history = []

        # Warm-up : la fenetre du modele en clotures avant le premier jour negocie
        self.SetWarmUp(self.seq_length)

        self.Log(f"DLLSTMAlgorithm initialise pour {self.SYMBOL}")

    def LoadModel(self):
        """Charger le modele et les parametres depuis ObjectStore.

        Un modele absent ou illisible arretent l'algorithme : aucun reseau neuf
        n'est construit pour trader a sa place.
        """
        if not self.ObjectStore.ContainsKey(self.MODEL_KEY):
            raise RuntimeError(
                f"Modele '{self.MODEL_KEY}' absent de l'ObjectStore : executer "
                "QC-Py-Research-02-LSTM-Python.ipynb pour l'entrainer et le sauvegarder."
            )

        try:
            model_bytes = self.ObjectStore.ReadBytes(self.MODEL_KEY)
            if model_bytes is None:
                raise ValueError("lecture nulle depuis l'ObjectStore")
            buffer = BytesIO(bytes(model_bytes))
            # Chargement sur (weights_only=True) : le chargeur sur ne materialize
            # que des tenseurs et des nombres Python ordinaires, sans jamais
            # reconstruire un objet arbitraire. Le carnet ecrit des `float(...)`
            # (et non des scalaires NumPy) pour `scaler_min` / `scaler_max` :
            # c'est la condition pour que ce mode sur accepte le checkpoint.
            checkpoint = torch.load(buffer, map_location='cpu', weights_only=True)

            self.scaler_min = float(checkpoint['scaler_min'])
            self.scaler_max = float(checkpoint['scaler_max'])
            self.seq_length = int(checkpoint['seq_length'])
            hidden_size = int(checkpoint['hidden_size'])
            num_layers = int(checkpoint['num_layers'])

            # Reseau construit dans une variable locale : self.model ne recoit
            # le modele qu'apres le chargement des poids.
            model = LSTMModel(hidden_size=hidden_size, num_layers=num_layers)
            model.load_state_dict(checkpoint['model_state_dict'])
            model.eval()
        except Exception as e:
            raise RuntimeError(
                f"Modele '{self.MODEL_KEY}' illisible ou incompatible : {e}. "
                "Re-executer QC-Py-Research-02-LSTM-Python.ipynb pour le regenerer."
            )

        self.model = model
        self.Log("Modele LSTM charge avec succes")
        self.Log(f"  - hidden_size: {hidden_size}")
        self.Log(f"  - num_layers: {num_layers}")
        self.Log(f"  - seq_length: {self.seq_length}")
        self.Log(f"  - scaler range: [{self.scaler_min:.2f}, {self.scaler_max:.2f}]")

    def OnData(self, data):
        """Appele a chaque nouveau point de donnees."""
        # Verifier qu'on a les donnees
        if self.symbol not in data:
            return

        bar = data[self.symbol]
        if bar is None:
            # La Slice peut presenter la cle sans barre de trade (jour sans
            # cotation SPY) ; rien a faire ce jour, la position est
            # maintenue.
            return

        price = float(bar.Close)
        self.price_history.append(price)
        if len(self.price_history) > self.seq_length:
            self.price_history = self.price_history[-self.seq_length:]

        # Pendant l'echauffement, on accumule les clotures sans negocier
        if self.IsWarmingUp:
            return

        # Attendre d'avoir assez de donnees
        if len(self.price_history) < self.seq_length:
            return

        # Convertir en tensor: (1, seq_length, 1)
        X = build_input(self.price_history[-self.seq_length:], self.scaler_min, self.scaler_max)

        # Prediction
        with torch.no_grad():
            pred_normalized = self.model(X).item()

        # Denormaliser
        predicted_price = pred_normalized * (self.scaler_max - self.scaler_min) + self.scaler_min

        # Calculer le rendement predit
        current_price = price
        predicted_return = (predicted_price - current_price) / current_price

        # Logique de trading basee sur la prediction
        if predicted_return > self.PREDICTION_THRESHOLD_LONG:
            # Le modele predit une hausse significative
            if not self.Portfolio[self.symbol].Invested:
                self.SetHoldings(self.symbol, self.POSITION_SIZE)
                self.Log(f"ACHAT: prix={current_price:.2f}, pred={predicted_price:.2f}, return={predicted_return:.2%}")

        elif predicted_return < self.PREDICTION_THRESHOLD_SHORT:
            # Le modele predit une baisse significative
            if self.Portfolio[self.symbol].Invested:
                self.Liquidate(self.symbol)
                self.Log(f"LIQUIDATION: prix={current_price:.2f}, pred={predicted_price:.2f}, return={predicted_return:.2%}")

        # Zone neutre: maintenir position actuelle

    def OnEndOfAlgorithm(self):
        """Appele a la fin de l'algorithme."""
        self.Log("Algorithme LSTM termine avec succes")
