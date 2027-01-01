# Trend Following Multi-Oracles (ID: 20216930)

[↑ Cours de trading quantitatif](../../README.md) · [Lire la logique des signaux](alpha.py)

Stratégie trend following avec oracles multiples (MACD, RSI, Bollinger).

Une vente peut-elle franchir tous les filtres ? Une stratégie contient une instruction pour ouvrir une position vendeuse. Peut-on trouver une seule suite de cours qui la déclenche ? Avant de lancer une longue simulation, il suffit parfois de suivre la valeur d'un argument à travers deux appels de fonction.

Ce projet rassemble des indicateurs de prix, de tendance et de volume. Chacun répond à une question différente. Pour comprendre la décision finale, il faut retrouver l'ordre des questions et savoir quelle réponse permet de passer à la suivante.

## Architecture (multi-fichiers)
- `main.py` - Algorithme principal, universe equity top 600
- `alpha.py` - Custom alpha avec 7+ indicateurs et scoring composite
- `trendCalculator.py` - Détection HH/HL/LL/LH (extrema locaux)
- `macd_oracle.py` - Oracle MACD (cross + seuils)
- `rsi_oracle.py` - Oracle RSI (convergence/divergence trend)
- `bollinger_oracle.py` - Oracle Bollinger (position relative)
- `research.ipynb` - Analyse SMA derivative et signaux (absent de ce dossier, voir la section Exécution)

## Concepts enseignés
- Multi-oracle scoring
- Détection de tendance (Higher Highs, Lower Lows)
- ATR trailing stop-loss
- EMA 50/200 cross confirmation
- ADX strength filter

## Description — De la tendance à l'ordre

Le programme commence par classer les actions selon le volume échangé en valeur. Il conserve jusqu'à 1 000 titres disposant de données fondamentales, puis applique des seuils de prix et de capitalisation pour en retenir au plus 600. Une fois la première sélection effectuée, la suivante est repoussée de 300 jours. Ce délai dépasse la durée de la simulation configurée.

Le modèle compte ensuite les observations où la moyenne mobile exponentielle à 50 périodes dépasse celle à 200 périodes. À partir de 210 observations favorables dans une fenêtre de capacité 250, il examine le scénario haussier. Les conditions s'enchaînent. Une réponse défavorable peut arrêter l'examen avant même que la pente de la moyenne, la force de la tendance ou le volume n'interviennent.

## Fichiers — Que décide chaque fonction ?

| Source | Question à suivre |
|---|---|
| [Programme principal](main.py) | Quels titres sont admissibles et comment une cible devient-elle une quantité à exécuter ? |
| [Modèle de signaux](alpha.py) | Quelles conditions mettent un titre en attente d'entrée ? Quand le prix confirme-t-il cette attente ? |
| [Détection de tendance](trendCalculator.py) | Comment les sommets et les creux locaux permettent-ils de caractériser la pente des prix et des indicateurs ? |
| [Bandes de Bollinger](bollinger_oracle.py) | De quel côté de la bande médiane se trouve le cours ? Quelle part du mouvement s'est faite de ce côté ? |
| [Écart des moyennes mobiles](macd_oracle.py) | Les valeurs du MACD respectent-elles le seuil demandé ? Le croisement de son histogramme intervient-il dans le résultat ? |
| [Force relative](rsi_oracle.py) | Le prix et l'indice de force relative (RSI) progressent-ils dans le même sens ? |

## Résultats — Suivre la valeur de `trend`

Dans `custom_alpha.Update`, les appels aux fonctions de Bollinger et du MACD passent tous deux la valeur `1` à l'argument `trend`. Supposons que la comparaison des moyennes conduise à examiner une vente. Le programme demande alors successivement un score de 2 aux deux fonctions, puis au RSI.

| Fonction | Réponses possibles avec `trend=1` | Condition nécessaire pour renvoyer 2 |
|---|---|---|
| `get_bollinger_buy_and_short` | 0, 0,5 ou 1 | `trend < 0` et des cours suffisamment souvent sous la médiane |
| `get_macd_score` | 0 ou 1 | `trend < 0` et des valeurs du MACD au-dessus du seuil prévu pour la vente |

**L'entrée vendeuse par cette succession de filtres est inaccessible.** Même si le RSI confirme une baisse, les deux premiers tests ne peuvent pas aboutir. Pour le MACD, essayez aussi de modifier le signe des valeurs de l'histogramme en gardant les valeurs du MACD constantes. Le calcul du croisement change la variable `cross`, que la fonction ne consulte plus pour former le score.

Une vente peut toutefois apparaître dans les ordres. Pour une position longue, le programme suit le prix le plus élevé atteint depuis l'entrée. Si le prix retombe de plus de deux fois l'amplitude moyenne des variations (ATR), il demande la liquidation. Cette sortie est programmée dans le modèle de signaux, même si le module de risque choisi dans `main.py` est `NullRiskManagementModel`.

## Exécution — Examiner une trace de simulation

Réunissez les modules Python de ce dossier dans un projet LEAN disposant de SciPy, des historiques de prix et des données fondamentales. Le programme demande des observations horaires du 18 juin au 18 septembre 2020, un capital de départ de 1 000 000 et SPY pour référence. Le dossier fournit le code de l'expérience. Il ne contient ni carnet de recherche ni relevé de performance.

1. Isolez le signal haussier initial sur `TYL`. Le programme le crée au premier passage, indépendamment des filtres ordinaires.
2. Sur un autre titre, relevez les scores avant chaque condition et la valeur de `look_for_entries`. Une candidature haussière attend encore un cours supérieur à la bande médiane pour émettre son signal.
3. Comparez la quantité cible avant et après le multiplicateur de 1,85. Le module d'exécution utilise le prix moyen pondéré par le volume (VWAP). Relevez séparément les ordres effectivement exécutés.

## Références — Vérifier l'âge des observations

L'indice directionnel moyen (ADX) sert à mesurer la force de la tendance. Le programme compare sa valeur actuelle aux extrêmes d'une fenêtre historique. Cherchez les appels à `adx_rolling`. Le remplissage initial ajoute des valeurs, tandis que `Update` actualise les autres fenêtres sans alimenter celle de l'ADX. Notez la date du maximum utilisé avant de l'interpréter comme un maximum récent.

Le [cours sur les indicateurs techniques](../../../Python/QC-Py-11-Technical-Indicators-Python.ipynb) fournit les repères pour relire ces fenêtres. Le [gabarit intermédiaire](../../templates/intermediate/README.md) permet ensuite d'étudier le chemin plus court d'un signal jusqu'à l'exécution.
