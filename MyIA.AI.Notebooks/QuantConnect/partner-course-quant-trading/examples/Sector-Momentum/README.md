# Sector Dual Momentum Strategy (ID: 20216980)

Stratégie de momentum sectoriel sur les constituants du SPY.

[↑ Cours de trading quantitatif](../../README.md) · [Carnet d'optimisation](QCPartner-01-Deep-Research-Optimization-Python.ipynb) · [Carnet de robustesse](QCPartner-02-Research-Robustness-Python.ipynb)

## Architecture
- `main.py` - Algorithme principal avec universe ETF SPY top 200 : il retient jusqu'à 200 composantes de SPY par pondération, construit le portefeuille par parité de risque et applique une protection suiveuse
- `DualMomentumAlphaModel.py` - Alpha model momentum sectoriel : il consolide les observations par semaine, applique les deux filtres puis garde au plus dix actions par capitalisation décroissante, tous secteurs retenus confondus
- `MyPcm.py` - Risk Parity Portfolio Construction avec leverage : variante qui règle le levier des titres à 1,5 ; le programme principal instancie directement le modèle standard de parité de risque
- `CustomImmediateExecutionModel.py` - Exécution avec leverage ajustable : il multiplie la quantité cible par 1,25 puis soustrait la quantité déjà détenue
- `FredRate.py` - Custom data: taux Fed Funds (FRED) ; source indépendante de la sélection courante, utile pour étudier le rôle de l'heure de publication d'une observation
- `QCPartner-01-Deep-Research-Optimization-Python.ipynb` - Deep Research : balayage des quatre leveurs du Sharpe (lookback, seuil VIX, levier, nombre de secteurs) sur 9 ETF sectoriels, avec diagnostic vrai signal vs artefact d'optimisation
- `QCPartner-02-Research-Robustness-Python.ipynb` - Robustesse : démontage du Sharpe 2.53 obtenu sur 7 mois de bull market 2024 (extension 2015-2025, régimes de marché, momentum hebdomadaire, sensibilité au levier)
- `QCPartner-01-Deep-Research-Optimization-Python_en.ipynb` - Version anglaise de `QCPartner-01-Deep-Research-Optimization-Python.ipynb`
- `QCPartner-02-Research-Robustness-Python_en.ipynb` - Version anglaise de `QCPartner-02-Research-Robustness-Python.ipynb`

## Description — Deux sélections successives

Le projet cherche à retenir des actions qui progressent au sein d'un secteur lui-même en hausse. Le *momentum* mesure ici la variation relative du cours sur une période. Dans le programme LEAN, la période est une semaine et le score sectoriel est la somme des variations des titres disponibles.

Supposons que deux actions d'un secteur affichent +5 % et −3 %. La somme est positive. Seule la première passe aussi le filtre individuel. Dans un autre secteur, +1 % et −2 % donnent une somme négative. Même le titre en hausse reste à l'écart. Cette règle conduit à se demander ce qui se passerait si un secteur comptait beaucoup plus de titres qu'un autre.

## Paramètres acceptés et règle exécutée

Le constructeur du modèle accepte une période de 180 jours et un nombre cible de quatre secteurs. Ces deux arguments sont mémorisés, mais la règle exécutée repose sur `MomentumPercent(1)` alimenté par des barres hebdomadaires et sur le signe de la somme sectorielle. Lorsque le VIX est disponible et dépasse 30, le modèle renvoie une liste de signaux vide ; il ne demande aucune liquidation à cet endroit. Si les données VIX sont absentes, le filtre est désactivé et le journal le signale.

## Résultats — Deux simulations à relire

### La grille de paramètres

Le [carnet d'optimisation](QCPartner-01-Deep-Research-Optimization-Python.ipynb) et sa [version anglaise](QCPartner-01-Deep-Research-Optimization-Python_en.ipynb) examinent neuf fonds sectoriels et affichent 320 combinaisons de paramètres. Le cas de référence annonce un rendement de 368 375 % et un recul maximal de −120,7 %. Avant de retenir le meilleur ratio de Sharpe, reprenez le calcul sur un exemple à deux journées : +10 % puis −10 %.

```python
from math import prod

rendements = [0.10, -0.10]
print(sum(1 + r for r in rendements))
print(round(100 * prod(1 + r for r in rendements), 2))
```

Le premier calcul donne 2. Il additionne les facteurs de croissance, ajoutant une unité à chaque observation. Le second compose ces facteurs et retrouve un capital de 99. C'est exactement le calcul que fait le carnet pour le rendement total : il additionne les `1 + r` au lieu de les composer. Pour mesurer la perte depuis le dernier sommet, il faut construire une courbe de capital composée ; le carnet utilise à cet endroit une somme cumulée des rendements.

Vérifiez ensuite la boucle temporelle. Le test d'appartenance à un mois de rééquilibrage peut réussir plusieurs jours de suite. La ligne de momentum du jour peut alors servir à sélectionner les actifs dont on comptabilise le rendement du même jour. Décalez la décision avant de chercher à interpréter le classement.

### La simulation hebdomadaire

Le [carnet de robustesse](QCPartner-02-Research-Robustness-Python.ipynb) et sa [version anglaise](QCPartner-02-Research-Robustness-Python_en.ipynb) décalent le signal d'une semaine et composent les rendements. Ils utilisent dix fonds sectoriels à poids égaux parmi ceux retenus. La demande d'historique commence en 2015. Après alignement des séries, les prix communs vont du 19 juin 2018 au 22 avril 2026 et donnent 410 observations hebdomadaires.

À exposition double, la sortie affiche un ratio de Sharpe de 0,697 et un recul maximal de −45,8 %. Dans les onze fenêtres successives du test walk-forward, le levier sélectionné est toujours de 1,00. Les [recommandations enregistrées](recommendations_robustness.json) proposent 1,50. Pour comprendre pourquoi le classement départage mal ces choix, multipliez tous les rendements par une constante positive. Leur moyenne et leur écart-type changent dans la même proportion. Leur rapport reste inchangé dans cette simulation simplifiée, alors que les pertes depuis le sommet changent.

## Exécution — Vérifier quelle stratégie tourne

Le calcul en Python ci-dessus se fait hors ligne. Pour exécuter les carnets, vérifiez la provenance et les bornes des séries de prix en cache. Les deux traductions reprennent les sorties de leurs originaux. Chaque paire documente une seule expérience.

Pour simuler la sélection d'actions, réunissez les modules Python du dossier dans LEAN avec les données de composition de SPY, les cours, les classifications sectorielles et le VIX. Le programme demande la période du 1er janvier 2015 au 1er janvier 2025 et un capital initial de 100 000. Contrôlez dans le journal si le filtre de volatilité est disponible.

Choisissez une cible de 12 unités pour une position de 8. Le module d'exécution vise 15 unités et commande donc 7 unités supplémentaires. Le réglage du levier autorisé sur le titre est une opération distincte. Cette vérification relie le calcul de quantité à l'ordre attendu sans attribuer au portefeuille d'actions les performances des fonds sectoriels.

## Concepts enseignés
- Dual momentum (sector + individual)
- Universe selection dynamique
- Custom data (FRED)
- Risk Parity

## Voir aussi

- [Le gabarit intermédiaire](../../templates/intermediate/README.md) — un exemple de signal jusqu'au rééquilibrage, avec les mêmes modules d'alpha framework.
- [Détecteur de canaux multi-échelles](../Crypto-MultiCanal/README.md) — un autre exemple de filtrage géométrique, sur BTCUSDT.
