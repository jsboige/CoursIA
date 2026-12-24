"""Tests hors QC des quantités envoyées par `main.py` (#34473).

Les trois méthodes de dimensionnement sont extraites de `main.py` par AST et
compilées seules : aucun import de Lean, aucune copie du code testé. Le courtier
simulé remplit chaque ordre aussitôt, au cours courant et sans frais.

Lancer : python -I tests/test_quantites.py -v
Contrôle négatif : BVT_MAIN=<copie de main.py d'avant le correctif> doit faire
échouer les tests du bitcoin et laisser passer celui des parts entières.
(`-I` ignore les variables PYTHON*, pas BVT_MAIN.)
"""
import ast
import math
import os
import unittest
from pathlib import Path
from types import SimpleNamespace

MAIN = Path(os.environ.get("BVT_MAIN", Path(__file__).resolve().parents[1] / "main.py"))
METHODES = {"_round_down", "_buy_sized_to_cash", "_trim_to_target"}


def charge_methodes(chemin):
    """Extrait les méthodes de dimensionnement et les constantes en capitales du module."""
    arbre = ast.parse(Path(chemin).read_text(encoding="utf-8"))
    constantes = [n for n in arbre.body if isinstance(n, ast.Assign)
                  and isinstance(n.value, ast.Constant)]
    classe = next(n for n in arbre.body
                  if isinstance(n, ast.ClassDef) and n.name == "BtcVolTargetAlgorithm")
    methodes = [n for n in classe.body
                if isinstance(n, ast.FunctionDef) and n.name in METHODES]
    espace = {"math": math, "OrderStatus": SimpleNamespace(INVALID="invalid")}
    module = ast.Module(body=constantes + methodes, type_ignores=[])
    exec(compile(module, str(chemin), "exec"), espace)
    return {n.name: espace[n.name] for n in methodes}


class Compte:
    """Compte au comptant d'un seul titre, avec remplissage immédiat au cours courant."""

    def __init__(self, titre, cours, detenu, liquidites):
        self.btc = "BTCUSD"
        self.titre = titre
        self.detenu = detenu
        self.orders_sent = 0
        self.orders_invalid = 0
        self.ordres = []
        self.portfolio = SimpleNamespace(cash=liquidites)
        self.securities = {titre: SimpleNamespace(
            price=cours, holdings=SimpleNamespace(holdings_value=detenu * cours))}
        for nom, fonction in charge_methodes(MAIN).items():
            setattr(self, nom, fonction.__get__(self))

    @property
    def valeur(self):
        return self.portfolio.cash + self.securities[self.titre].holdings.holdings_value

    def market_order(self, titre, quantite):
        cours = self.securities[titre].price
        self.ordres.append(quantite)
        self.detenu += quantite
        self.portfolio.cash -= quantite * cours
        self.securities[titre].holdings.holdings_value = self.detenu * cours
        return SimpleNamespace(status="filled")

    def rebalance(self, poids):
        """Même enchaînement que `on_data` : la vente d'abord, puis l'achat."""
        cible = self.valeur * poids
        self._trim_to_target(self.titre, cible)
        self._buy_sized_to_cash(self.titre, cible)


class QuantitesBitcoin(unittest.TestCase):

    def test_vente_de_sept_points(self):
        # 100 000 dollars, bitcoin à 40 000 : 57 % détenus, 50 % visés.
        compte = Compte("BTCUSD", 40_000.0, 1.425, 43_000.0)
        compte.rebalance(0.50)
        self.assertEqual(len(compte.ordres), 1)
        self.assertAlmostEqual(compte.ordres[0], -0.175, delta=1e-6)

    def test_achat_de_sept_points(self):
        compte = Compte("BTCUSD", 40_000.0, 1.075, 57_000.0)
        compte.rebalance(0.50)
        self.assertEqual(len(compte.ordres), 1)
        self.assertAlmostEqual(compte.ordres[0], 0.175, delta=1e-6)

    def test_poids_atteint_quand_un_bitcoin_depasse_la_cible(self):
        # Bitcoin à 90 000 : la cible de 40 % vaut moins d'un bitcoin entier.
        compte = Compte("BTCUSD", 90_000.0, 0.0, 100_000.0)
        compte.rebalance(0.40)
        poids = compte.detenu * 90_000.0 / compte.valeur
        self.assertAlmostEqual(poids, 0.40, delta=1e-5)

    def test_achat_borne_par_les_liquidites(self):
        compte = Compte("BTCUSD", 40_000.0, 0.0, 100_000.0)
        compte.rebalance(1.0)
        self.assertLessEqual(compte.ordres[0] * 40_000.0, 99_500.0)
        self.assertGreater(compte.ordres[0] * 40_000.0, 99_499.0)


class QuantitesFonds(unittest.TestCase):

    def test_parts_entieres(self):
        compte = Compte("SPY", 333.0, 0, 100_000.0)
        compte.rebalance(0.60)
        self.assertEqual(compte.ordres, [180])
        self.assertIsInstance(compte.ordres[0], int)


if __name__ == "__main__":
    unittest.main()
