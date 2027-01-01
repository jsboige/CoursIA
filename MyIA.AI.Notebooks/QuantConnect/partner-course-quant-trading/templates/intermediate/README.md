# Template Intermédiaire - Stratégie Momentum avec Alpha Framework

[↑ Cours de trading quantitatif](../../README.md) · [Ouvrir le programme](main.py)

## Description

Ce template implémente une **stratégie de momentum ranking** sur les actions du S&P 500.
L'algorithme sélectionne les 100 plus gros composants du SPY par pondération,
calcule leur momentum sur 90 jours, et investit de maniere égale dans ceux
dont le momentum est positif. Un trailing stop à 5 % protège chaque position.

**Période de backtest** : Janvier 2021 - Décembre 2024
**Capital initial** : 100 000 USD (compte marge Interactive Brokers)
**Rebalancement** : Mensuel (premier jour de bourse du mois)

## Comment lire ce README

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture).

- **Pour suivre un titre**, commencez par le filtre sur les composantes de SPY.
- **Pour comprendre les dates**, comparez l'instant où le signal est émis à son échéance et au calendrier de construction du portefeuille.
- **Pour vérifier le résultat**, relevez dans une simulation les cibles et les ordres associés à un seul symbole.

## Concepts de l'Alpha Framework

QuantConnect décompose une stratégie en modules indépendants,
ce qui permet de modifier un composant sans toucher aux autres :

| Module | Role | Classe utilisée |
|--------|------|-----------------|
| **AlphaModel** | Generer des signaux (Insights) haussiers/baissiers | `MomentumAlphaModel` (custom, MomentumPercent 90j) |
| **PortfolioConstructionModel** | Convertir les Insights en allocations cibles | `EqualWeightingPortfolioConstructionModel` |
| **RiskManagementModel** | Ajuster ou liquider des positions selon le risque | `TrailingStopRiskManagementModel(0.05)` |
| **ExecutionModel** | Envoyer les ordres au marché | `ImmediateExecutionModel` |

### Flux de données

```
Donnees de marche
    |
    v
AlphaModel.update()  -->  Liste d'Insights (direction, duree, magnitude)
    |
    v
PortfolioConstructionModel  -->  Allocations cibles (% du portefeuille)
    |
    v
RiskManagementModel  -->  Ajustements (trailing stop, max drawdown)
    |
    v
ExecutionModel  -->  Ordres envoyes au courtier
```

## Le parcours d'un titre, du filtre SPY à l'ordre exécuté

Dans le [gabarit starter](../starter/README.md), la comparaison des moyennes et la demande d'achat tiennent dans la même fonction. Ici, plusieurs modules se partagent la décision. Pour comprendre l'architecture, suivez un titre, de son entrée dans l'univers jusqu'à l'ordre exécuté.

| Étape dans [main.py](main.py) | Ce qui s'y produit |
|---|---|
| `filter_universe` | Écarter les poids absents ou non positifs, trier les autres par ordre décroissant et conserver jusqu'à 100 composantes. |
| `on_securities_changed` | Associer à chaque titre entrant un indicateur de variation relative du cours sur 90 périodes quotidiennes. Retirer du dictionnaire les indicateurs des titres sortants. |
| `MomentumAlphaModel.update` | Émettre un signal haussier, appelé `Insight`, quand le titre dispose d'une barre de prix, que son indicateur est prêt et que sa variation est positive. |
| `EqualWeightingPortfolioConstructionModel` | Transformer les signaux en cibles de même poids, avec une règle de calendrier en début de mois. |
| `TrailingStopRiskManagementModel` | Réexaminer les positions à partir d'un seuil de protection suiveuse de 5 %. |
| `ImmediateExecutionModel` | Transmettre les ajustements nécessaires pour rejoindre les cibles retenues. |

Le classement initial repose sur la pondération dans le fonds : le filtre trie sur le champ `weight` et conserve les cent premiers. Les commentaires de `main.py` évoquent par endroits le volume échangé ; le code filtre et trie sur le poids.

## Trois dates à ne pas confondre

La méthode `update` examine le signe du momentum à chaque appel. Elle peut donc répéter un signal positif. À zéro ou en dessous, elle n'émet aucun nouveau signal. Par exemple, supposons un indicateur prêt à chaque appel, du 14 au 17 du mois :

| Appel | Momentum | Nouveau signal produit par le modèle |
|---|---|---|
| 14 du mois | −1 % | Aucun |
| 15 du mois | +2 % | Hausse, échéance en fin de mois |
| 16 du mois | +2 % | Nouvelle indication de hausse, même échéance |
| 17 du mois | 0 % | Aucun |

Pour connaître le sort de la position le 17, examinez les signaux encore actifs, puis les cibles et la décision du module de risque.

Trois dates interviennent, et elles ne se confondent pas. L'échéance `Expiry.END_OF_MONTH` borne la durée de validité du signal. Le constructeur de portefeuille reçoit pour sa part une règle de début de mois liée à SPY. Enfin, trente minutes après l'ouverture de la première séance du mois, `trigger_rebalance` lève un drapeau que `on_data` abaisse après avoir compté les positions. Ce drapeau ne sert qu'à écrire une ligne dans le journal : ni le modèle de signaux ni le constructeur de portefeuille ne le consultent.

## Fichiers

| Fichier | Description |
|---------|-------------|
| `main.py` | Algorithme complet : classe `MomentumAlphaModel` + `IntermediateMomentumAlgorithm` |

## Installation — Retrouver les décisions dans LEAN

Créez un projet Python de simulation dans l'environnement du cours et utilisez [main.py](main.py). Vérifiez la disponibilité des compositions historiques de SPY et des prix quotidiens de ses composantes. Le code fixe la période du 1er janvier 2021 au 31 décembre 2024, un capital de 100 000 et un compte sur marge simulé.

La préparation dure 100 jours calendaires, soit environ 70 séances. L'indicateur, lui, porte sur 90 séances : il n'est donc pas encore prêt quand la préparation s'achève, et les premiers signaux arrivent quelques semaines plus tard. Un titre qui vient d'entrer dans l'univers attend de la même façon. Contrôlez `is_ready` avant d'interpréter une absence de signal, puis essayez une préparation plus longue.

Pour vérifier le calendrier, notez séparément la date du premier signal positif, sa date d'expiration, la première cible non nulle et l'heure du premier ordre exécuté. Le message mensuel indique combien de positions sont actives. Seule la trace des cibles et des ordres permet de reconstituer les changements intervenus entre deux messages. Le gabarit ne fournit aucune trace historique de référence.

## Modifications suggérées

Voici des pistes pour personnaliser et améliorer la stratégie :

### 1. Modifier la période de lookback
Changer `lookback=90` dans `MomentumAlphaModel` (ex: 60, 120 ou 252 jours).
Un lookback plus court réagit plus vite mais génère plus de turnover.

### 2. Ajouter un filtre RSI
Combiner le momentum avec un filtre RSI pour éviter d'acheter des titres
en zone de surachat :

```python
# Dans on_securities_changed :
self.rsi[sym] = algorithm.RSI(sym, 14, Resolution.DAILY)

# Dans update, ajouter la condition :
if indicator.current.value > 0 and self.rsi[symbol].current.value < 70:
    insights.append(...)
```

### 3. Filtrage sectoriel
Utiliser `security.Fundamentals.AssetClassification.MorningstarSectorCode`
pour concentrer la stratégie sur certains secteurs (technologie, santé, etc.)
ou pour diversifier en limitant le nombre de titres par secteur.

### 4. Changer le modèle de construction de portefeuille
Remplacer `EqualWeightingPortfolioConstructionModel` par :
- `InsightWeightingPortfolioConstructionModel` : pondère par la magnitude des Insights
- `MeanVarianceOptimizationPortfolioConstructionModel` : optimisation Markowitz
- `RiskParityPortfolioConstructionModel` : parité de risque (voir exemple Sector-Momentum)

### 5. Ajuster le trailing stop
Modifier le seuil de 5 % ou combiner avec `MaximumDrawdownPercentPerSecurity(0.10)`
pour une gestion du risque en couches.

---

## Recherche — Réserver l'émission des signaux à la première séance du mois

Dans une copie, conditionnez explicitement l'émission des signaux à la première séance du mois. Conservez les mêmes données et paramètres. Comparez le nombre de signaux, les changements de cibles et la rotation du portefeuille. Une réduction du nombre de signaux entraîne-t-elle une réduction proportionnelle des transactions ? Reprenez ensuite l'expérience avec une autre durée de momentum.

---

## Concepts QC couverts par ce template

- **Universe Selection** : filtrage dynamique via `universe.etf()` et callback de filtre
- **Alpha Framework** : les modules (Alpha, PCM, Risk, Exécution)
- **Indicateurs intégrés** : `MomentumPercent` (MOMP) avec enregistrement automatique
- **Insights** : signaux avec direction, durée (`Expiry.END_OF_MONTH`) et confiance
- **ScheduledEvent** : déclenchement périodique (`date_rules.month_start`)
- **Warm-up** : période de chauffe pour initialiser les indicateurs avant le trading
- **BrokerageModel** : simulation réaliste Interactive Brokers avec frais et marge

---

## Pour aller plus loin

- Consulter les notebooks [QC-Py-13](../../../Python/QC-Py-13-Alpha-Models-Python.ipynb) (Alpha Framework) et [QC-Py-10](../../../Python/QC-Py-10-Risk-Portfolio-Management-Python.ipynb) (Risk Management)
- Etudier l'exemple [Sector-Momentum](../../examples/Sector-Momentum/README.md) pour le momentum dual avec parité de risque
- Etudier l'exemple [Trend-Following](../../examples/Trend-Following/README.md) pour combiner plusieurs indicateurs
- Le [gabarit avancé](../advanced/README.md) pose à son tour la question des dates, cette fois au moment de l'apprentissage.
- Documentation officielle : https://www.quantconnect.com/docs/v2/writing-algorithms/algorithm-framework
