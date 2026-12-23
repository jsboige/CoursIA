# DL-LSTM — Prévoir la clôture de SPY avec un LSTM bidirectionnel

Ce projet QuantConnect entraîne dans un carnet QuantBook un LSTM PyTorch bidirectionnel (deux couches de 50 unités) qui prévoit la clôture suivante de SPY à partir des vingt dernières. L'algorithme LEAN recharge un modèle depuis l'Object Store, achète quand la hausse prévue dépasse 1 % et liquide sous −1 %. Sur les 554 dates de test du carnet, le LSTM se trompe en moyenne de 9,94 dollars, contre 3,63 pour la simple recopie de la dernière clôture ; le verdict du carnet est INCONCLUSIVE.

**Classe d'actifs :** actions US via ETF (SPY)
**Cloud project ID :** aucun (exécution locale ; `cloud-id` vide dans `config.json`)

## Le dernier prix est un adversaire difficile

Pour prévoir la prochaine clôture de SPY, commencez par recopier celle d’aujourd’hui. Cette règle de persistance ne demande aucun entraînement. Sur les dates de test du [carnet](quantbook.ipynb), elle se trompe en moyenne de 3,63 dollars. Le réseau LSTM se trompe de 9,94 dollars. Sa simulation de portefeuille affiche pourtant un Sharpe de 1,691. Comment ces résultats peuvent-ils coexister ?

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture).

Regardez [la courbe des prix](lstm_results.png) en gardant la persistance sous les yeux. Retrouvez ensuite [les erreurs sur les mêmes dates](#objectif--prévoir-la-clôture-suivante) et [les jours où la prévision déclenche un ordre](#mesures--quand-une-erreur-change-la-position). Pour lancer LEAN, vérifiez d’abord [la clé du modèle](#exécution).

## Description

Stratégie LSTM de deep learning sous **PyTorch**. Prédit le **prix normalisé** de SPY à J+1 à partir d'une séquence de 20 prix normalisés (min-max scaling ajusté sur le train uniquement) ; la prédiction est dénormalisée en prix, puis convertie en rendement prédit pour la décision d'achat/liquidation.

## Objectif — Prévoir la clôture suivante

À la clôture, le réseau dispose des vingt derniers prix. Deux couches LSTM bidirectionnelles de cinquante unités parcourent cette séquence dans les deux sens. Le parcours à rebours commence au dernier cours déjà connu. Le prix de la séance suivante reste à l’extérieur de la fenêtre.

Le carnet réserve trois blocs de **dates cibles**. Les premiers jours d’un nouveau bloc peuvent prendre appui sur les vingt cours qui précèdent sa frontière. Ces prix sont alors connus. Les minimum et maximum qui servent à normaliser toutes les séquences restent ceux de l’apprentissage, soit 153,78 et 448,37 dollars. Un cours ultérieur supérieur à 448,37 donne donc une valeur normalisée supérieure à un.

| Rôle | Première cible | Dernière cible | Exemples |
|---|---|---|---:|
| Apprentissage | 2 février 2015 | 9 septembre 2022 | 1 916 |
| Validation | 12 septembre 2022 | 16 octobre 2023 | 276 |
| Test final | 17 octobre 2023 | 31 décembre 2025 | 554 |

La [figure enregistrée](lstm_results.png) juxtapose les pertes d’apprentissage et de validation sur cinquante époques et les cent premières prévisions de test. L’allure des trois courbes de prix est proche. Pour trancher, mesurez l’erreur sur toutes les dates cibles, en dollars après inversion de la normalisation.

| Prévision | Erreur absolue moyenne | Erreur quadratique moyenne | Biais signé |
|---|---:|---:|---:|
| LSTM | 9,94 $ | 161,6411 $² | −8,7390 $ |
| Dernière clôture connue | 3,63 $ | 29,7187 $² | −0,4623 $ |

Le réseau sous-estime le prix en moyenne. Il prévoit correctement la direction dans 44,2 % des cas. Annoncer systématiquement une hausse donne 58,5 % sur ces mêmes dates.

## Mesures — Quand une erreur change la position

Le portefeuille commence en liquidités. Une prévision de hausse supérieure à 1 % le fait acheter. Une prévision de baisse supérieure à 1 % en valeur absolue lui fait vendre ses parts. Entre les deux seuils, il conserve sa position. Ainsi, prévoir 100,60 dollars pour demain quand SPY clôture à 100 laisse le portefeuille investi s’il l’était déjà, en liquidités sinon.

Le carnet déduit cinq points de base par unité échangée, liquidation finale comprise. Il en compte quatre sur le test. Le portefeuille est investi 32,1 % du temps. Le Sharpe à taux nul atteint 1,691, le rendement annualisé 16,9 % et le recul maximal 5,4 %. Conserver SPY avec frais d’entrée et de sortie donne 24,1 % de rendement annualisé.

La prévision est évaluée tous les jours. Le portefeuille, lui, ne supporte les variations de SPY que lorsqu’il est investi. Quelques franchissements de seuil peuvent ainsi déterminer une grande partie de son parcours. Avec une seule séparation temporelle et la graine 42, le verdict reste **`INCONCLUSIVE`**.

<details>
<summary>Reprendre les trois exercices du carnet</summary>

1. Construisez les ensembles de dates cibles et vérifiez les deux frontières en tenant compte des vingt prix nécessaires à la première prévision.
2. Sur chaque date du test, soustrayez les deux pertes quadratiques et rapprochez la différence moyenne des biais signés.
3. Recalculez la performance à zéro, cinq et dix points de base par unité échangée. Gardez les mêmes prévisions et les mêmes positions, y compris la liquidation finale.

</details>

## Paramètres de l'algorithme LEAN

| Paramètre | Valeur |
|--------|-------|
| Modèle | LSTM bidirectionnel (PyTorch), deux couches de 50 unités, puis `fc1` et `fc2` |
| Rééquilibrage | Quotidien (une décision à chaque barre journalière) |
| Seuils | achat au-dessus de +1 % de hausse prévue, liquidation sous −1 % |
| Clé Object Store lue | `lstm_spy_model` |
| Période et capital | 2025-01-01 → 2026-01-01, 100 000 dollars |

Le [relevé historique](../../../../docs/qc/qc-strategies-status.md) cite un Sharpe de 0,525, un rendement annualisé de 11,29 % et un recul de 32,5 % sur 2 766 jours. Il ne permet pas de rattacher cette mesure au modèle du test de 554 dates ni à l’année 2025 seule.

## Fichiers

- `main.py` — stratégie (algorithme LEAN, modèle LSTM PyTorch embarqué, SPY en barres journalières)
- `quantbook.ipynb` — notebook de recherche QuantBook : entraînement du LSTM PyTorch sur les prix normalisés SPY, découpage chronologique apprentissage / validation / test (1 916, 276 et 554 dates cibles, soit environ 80/20 entre apprentissage-validation et test) avec évaluation sur le test
- `config.json` — configuration du projet (identifiant Cloud vide)
- `lstm_results.png` — pertes d'apprentissage et de validation, cent premières prévisions de test
- `ARCHIVE.md` — état antérieur aux sorties actuelles du carnet

[quantbook.ipynb](quantbook.ipynb) contient l’apprentissage PyTorch, l’évaluation et la sauvegarde du modèle de recherche. [main.py](main.py) charge un modèle existant et traite les barres journalières. La [configuration](config.json) laisse l’identifiant Cloud vide. [L’archive](ARCHIVE.md) décrit un état antérieur aux sorties actuelles du carnet.

## Exécution

**Lean CLI :** `lean backtest "MyIA.AI.Notebooks/QuantConnect/projects/DL-LSTM"`
**QC Cloud :** pas encore déployé ; copier les fichiers dans un nouveau projet QC Cloud pour le lancer.

**Vérifiez les deux clés de l’Object Store.** Le carnet écrit `lstm_spy_research_validation_model`. L’algorithme lit `lstm_spy_model`. Avant de le lancer, assurez-vous que cette seconde clé contient un modèle compatible et de provenance connue. Vérifiez les poids, les bornes de normalisation, la longueur de séquence et la dernière date utilisée pour apprendre. Le [carnet de recherche associé au message de chargement](../../Python/research/QC-Py-Research-02-LSTM-Python.ipynb) écrit bien `lstm_spy_model`. Il définit toutefois un réseau unidirectionnel avec une couche de sortie `fc`, alors que `main.py` attend un réseau bidirectionnel avec `fc1` et `fc2`. Une clé identique ne garantit donc pas que les poids puissent être chargés. Pour un essai isolé, utilisez une copie du programme et une clé distincte pointant vers un export compatible. Conservez le modèle de recherche et ses métadonnées.

Avec [LEAN et les données journalières](../../GETTING-STARTED.md), lancez depuis la racine du dépôt la commande suivante.

```bash
lean backtest "MyIA.AI.Notebooks/QuantConnect/projects/DL-LSTM"
```

Le programme couvre 2025 avec 100 000 dollars au départ. Contrôlez le journal de chargement. Sans modèle disponible, aucune prévision n’est possible. Le programme commence à remplir sa propre liste de prix après la mise en route du moteur et attend vingt cours avant la première décision.

[Retrouver les projets](../README.md) · [Passer du prix au rendement](../ML-DeepLearning/README.md) · [Passer du rendement à son signe](../LSTM-Forecasting/README.md)
