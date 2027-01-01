#region imports
from AlgorithmImports import *
#endregion

import json
import numpy as np


# Ordre de reference des quinze variables de QC-Py-Research-01-Classification-Python.ipynb
FEATURE_COLS = [
    'rsi_14', 'ema_10', 'ema_20', 'ema_50',
    'macd_line', 'macd_signal', 'macd_histogram',
    'returns_1d', 'returns_5d', 'returns_10d',
    'price_ema10_ratio', 'price_ema20_ratio', 'price_ema50_ratio',
    'volatility_10d', 'volatility_20d'
]

# Nombre minimal de clotures pour calculer les quinze variables a la derniere date :
# 21 (vingt rendements pour volatility_20d), la RSI en demande 15.
MIN_CLOSES = 21


def _ewm(values, span):
    """Moyenne mobile exponentielle, identique a pandas ewm(span=span, adjust=False).

    La premiere valeur est recopiee telle quelle, puis y[t] = alpha * x[t] + (1 - alpha) * y[t-1].
    """
    alpha = 2.0 / (span + 1.0)
    out = np.empty(len(values), dtype=float)
    y = float(values[0])
    out[0] = y
    for i in range(1, len(values)):
        y = alpha * float(values[i]) + (1.0 - alpha) * y
        out[i] = y
    return out


def compute_features(closes):
    """Calcule les quinze variables du carnet a la derniere cloture.

    `closes` : liste des clotures, de la plus ancienne a la plus recente. Les formules
    reproduisent celles du carnet (RSI a moyenne simple, EMA et MACD exponentiels avec
    `adjust=False`, rendements `pct_change`, volatilite `rolling(...).std()`, soit ddof=1).
    Retourne un dictionnaire nom -> valeur, ou None si la fenetre est trop courte.
    """
    n = len(closes)
    if n < MIN_CLOSES:
        return None

    closes = np.asarray(closes, dtype=float)
    returns = closes[1:] / closes[:-1] - 1.0

    # RSI a moyenne simple sur les 14 derniers ecarts (comme compute_rsi du carnet)
    deltas = closes[1:] - closes[:-1]
    last_deltas = deltas[-14:]
    gain = float(np.mean(np.where(last_deltas > 0, last_deltas, 0.0)))
    loss = float(np.mean(np.where(last_deltas < 0, -last_deltas, 0.0)))
    if loss == 0.0:
        rsi_14 = 100.0
    else:
        rsi_14 = 100.0 - 100.0 / (1.0 + gain / loss)

    ema_10 = _ewm(closes, 10)
    ema_20 = _ewm(closes, 20)
    ema_50 = _ewm(closes, 50)
    macd_line = _ewm(closes, 12) - _ewm(closes, 26)
    macd_signal = _ewm(macd_line, 9)
    macd_histogram = macd_line - macd_signal

    last_close = float(closes[-1])
    ema_10_last = float(ema_10[-1])
    ema_20_last = float(ema_20[-1])
    ema_50_last = float(ema_50[-1])

    return {
        'rsi_14': rsi_14,
        'ema_10': ema_10_last,
        'ema_20': ema_20_last,
        'ema_50': ema_50_last,
        'macd_line': float(macd_line[-1]),
        'macd_signal': float(macd_signal[-1]),
        'macd_histogram': float(macd_histogram[-1]),
        'returns_1d': last_close / float(closes[-2]) - 1.0,
        'returns_5d': last_close / float(closes[-6]) - 1.0,
        'returns_10d': last_close / float(closes[-11]) - 1.0,
        'price_ema10_ratio': last_close / ema_10_last,
        'price_ema20_ratio': last_close / ema_20_last,
        'price_ema50_ratio': last_close / ema_50_last,
        'volatility_10d': float(np.std(returns[-10:], ddof=1)),
        'volatility_20d': float(np.std(returns[-20:], ddof=1)),
    }


class JsonForest:
    """Foret de classification lue depuis un JSON, sans deserialisation pickle.

    Le carnet entrainant un `RandomForestClassifier` de scikit-learn, le modele
    est ecrit sous la forme d'une liste d'arbres (enfants, seuil, repartition
    des classes aux feuilles). Cette classe reproduit la regle de
    `RandomForestClassifier.predict_proba` : moyenne, sur les arbres, de la
    repartition des classes a la feuille atteinte.

    Format ecrit par le carnet (QC-Py-Research-01-Classification-Python.ipynb) :

        {'format': 'coursia-json-forest-v1',
         'classes': [0, 1],
         'trees': [{'children_left': [...], 'children_right': [...],
                    'feature': [...], 'threshold': [...],
                    'value': [[p_classe_0, p_classe_1], ...]}, ...]}

    `value` est la repartition des classes du noeud ; elle est renormalisee a
    la feuille, comme le fait scikit-learn.
    """

    FORMAT = 'coursia-json-forest-v1'

    def __init__(self, payload):
        if not isinstance(payload, dict) or payload.get('format') != self.FORMAT:
            seen = payload.get('format') if isinstance(payload, dict) else type(payload).__name__
            raise ValueError(
                f"format de foret inconnu (attendu '{self.FORMAT}'), lu : {seen}"
            )
        self.classes_ = np.array(payload['classes'], dtype=int)
        self._trees = payload['trees']
        if not self._trees:
            raise ValueError("foret sans arbre")

    @property
    def n_trees(self):
        return len(self._trees)

    def predict_proba(self, X):
        """Probabilites de classe, comme `RandomForestClassifier.predict_proba`."""
        X = np.atleast_2d(np.asarray(X, dtype=float))
        out = np.zeros((X.shape[0], len(self.classes_)), dtype=float)
        for tree in self._trees:
            left = tree['children_left']
            right = tree['children_right']
            feature = tree['feature']
            threshold = tree['threshold']
            value = tree['value']
            for i in range(X.shape[0]):
                node = 0
                while left[node] != -1:
                    node = left[node] if X[i, feature[node]] <= threshold[node] else right[node]
                leaf = value[node]
                total = float(sum(leaf))
                if total > 0.0:
                    out[i] += [v / total for v in leaf]
        return out / len(self._trees)


class MLClassificationAlgorithm(QCAlgorithm):
    """
    Algorithme de trading utilisant un modele de classification ML
    (RandomForest) charge depuis ObjectStore, sous forme JSON.

    Workflow:
    1. Entrainer le modele dans QC-Py-Research-01-Classification-Python.ipynb
       (ou projects/ML-Classification/quantbook.ipynb)
    2. Sauvegarder dans ObjectStore via qb.object_store.save_bytes()
    3. Charger dans cet algorithme et utiliser pour les predictions

    Le modele predit la direction du marche (hausse/baisse) a J+1.
    """

    # Cles ObjectStore
    MODEL_KEY = "classification_model"
    CONFIG_KEY = "classification_config"

    # Parametres de trading
    SYMBOL = "SPY"
    CONFIDENCE_LONG_THRESHOLD = 0.55  # Probabilite min pour aller long
    CONFIDENCE_SHORT_THRESHOLD = 0.45  # Probabilite max pour liquider
    POSITION_SIZE = 1.0  # Taille de position (100% du portfolio)

    # Fenetre de clotures servant aux calculs (plus ancienne -> plus recente).
    # 260 seances : l'ecart d'amorcage des EMA (span 50) face a un historique complet
    # vaut environ (1 - 2/51)^260, soit moins de 1e-4 en relatif.
    WINDOW_SIZE = 260

    def Initialize(self):
        """Initialisation de l'algorithme."""
        # Fenetre posterieure a l'apprentissage : QC-Py-Research-01 apprend jusqu'au
        # 2025-11-06 (test jusqu'au 2026-06-09), le quantbook du projet apprend
        # jusqu'au 2023-10-20 (test jusqu'au 2025-12-30). Le backtest commence apres
        # les deux historiques.
        self.SetStartDate(2026, 6, 10)
        self.SetEndDate(2027, 1, 1)
        self.SetCash(100000)
        self.SetBrokerageModel(BrokerageName.INTERACTIVE_BROKERS_BROKERAGE, AccountType.MARGIN)

        # Ajouter le symbole
        self.symbol = self.AddEquity(self.SYMBOL, Resolution.Daily).Symbol

        # Fenetre des clotures, remplie pendant l'echauffement
        self.closes = []

        # Charger le modele depuis ObjectStore (leve si absent ou illisible)
        self.load_model()

        # Warm-up : 260 clotures pour que la fenetre soit pleine au premier jour negocie
        self.SetWarmUp(self.WINDOW_SIZE)

        self.Log(f"MLClassificationAlgorithm initialise pour {self.SYMBOL}")

    def load_model(self):
        """Charger le modele et la configuration depuis ObjectStore.

        Un modele absent ou illisible arretent l'algorithme avec un message explicite.
        """
        if not self.ObjectStore.ContainsKey(self.MODEL_KEY):
            raise RuntimeError(
                f"Modele '{self.MODEL_KEY}' absent de l'ObjectStore : executer "
                "QC-Py-Research-01-Classification-Python.ipynb (ou "
                "projects/ML-Classification/quantbook.ipynb) pour l'entrainer et le sauvegarder."
            )

        try:
            model_bytes = self.ObjectStore.ReadBytes(self.MODEL_KEY)
            if model_bytes is None:
                raise ValueError("lecture nulle depuis l'ObjectStore")
            # Producer = carnet de recherche, qui ecrit le modele en JSON
            # (liste d'arbres) ; aucun pickle n'est deserialise ici.
            payload = json.loads(bytes(model_bytes).decode('utf-8'))
            model = JsonForest(payload)
        except Exception as e:
            raise RuntimeError(
                f"Modele '{self.MODEL_KEY}' illisible : {e}. Re-executer "
                "QC-Py-Research-01-Classification-Python.ipynb pour le regenerer."
            )

        self.model = model
        self.config = {}
        self.feature_cols = list(FEATURE_COLS)

        # La configuration est facultative : sans elle, l'ordre de reference s'applique
        if self.ObjectStore.ContainsKey(self.CONFIG_KEY):
            try:
                config_bytes = self.ObjectStore.ReadBytes(self.CONFIG_KEY)
                self.config = json.loads(bytes(config_bytes).decode('utf-8'))
                if self.config.get('feature_cols'):
                    self.feature_cols = list(self.config['feature_cols'])
            except Exception as e:
                self.Log(f"Configuration '{self.CONFIG_KEY}' illisible, colonnes de reference gardees: {e}")

        self.Log(f"Modele charge: foret JSON, {self.model.n_trees} arbres, "
                 f"classes {list(self.model.classes_)}")
        if 'accuracy_test' in self.config:
            self.Log(f"Accuracy test: {self.config['accuracy_test']:.2%}")

    def OnData(self, data: Slice):
        """Traitement des donnees de marche."""
        # ContainsKey peut etre True avec une valeur None (jour de gap/delist)
        if not data.ContainsKey(self.symbol) or data[self.symbol] is None:
            return

        close = float(data[self.symbol].Close)
        self.closes.append(close)
        if len(self.closes) > self.WINDOW_SIZE:
            self.closes = self.closes[-self.WINDOW_SIZE:]

        # Pendant l'echauffement, on accumule les clotures sans negocier
        if self.IsWarmingUp:
            return

        features = self.build_features()
        if features is None:
            return

        # Faire la prediction
        try:
            X = np.array([[features[name] for name in self.feature_cols]], dtype=float)
            proba = self.model.predict_proba(X)[0]
            classes = list(self.model.classes_)
            confidence_up = float(proba[classes.index(1)]) if 1 in classes else float(proba[-1])
            self.execute_trading_logic(confidence_up, close)
        except Exception as e:
            self.Log(f"Erreur prediction: {e}")

    def build_features(self):
        """Construire les quinze variables de la derniere cloture, comme le carnet."""
        if len(self.closes) < MIN_CLOSES:
            return None
        try:
            return compute_features(self.closes)
        except Exception as e:
            self.Log(f"Erreur construction features: {e}")
            return None

    def execute_trading_logic(self, confidence_up: float, current_price: float):
        """
        Executer la logique de trading basee sur la confiance du modele.

        Args:
            confidence_up: Probabilite predite de hausse (0-1)
            current_price: Prix actuel
        """
        # Log la prediction
        self.Log(f"Prediction: hausse={confidence_up:.2%}, baisse={1-confidence_up:.2%}")

        # Logique de trading
        if confidence_up > self.CONFIDENCE_LONG_THRESHOLD:
            # Signal haussier fort - acheter
            if not self.Portfolio[self.symbol].Invested:
                self.SetHoldings(self.symbol, self.POSITION_SIZE)
                self.Log(f"ACHAT: confiance={confidence_up:.2%} > {self.CONFIDENCE_LONG_THRESHOLD}")

        elif confidence_up < self.CONFIDENCE_SHORT_THRESHOLD:
            # Signal baissier - liquider
            if self.Portfolio[self.symbol].Invested:
                self.Liquidate(self.symbol)
                self.Log(f"LIQUIDATION: confiance={confidence_up:.2%} < {self.CONFIDENCE_SHORT_THRESHOLD}")

        # Zone neutre: ne rien faire si deja investi, ne pas acheter si pas investi

    def OnEndOfAlgorithm(self):
        """Appele a la fin de l'algorithme."""
        self.Log("Algorithme termine avec succes")
