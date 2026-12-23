# Corrective-AI — Apprendre aussi des ordres refusés

À trois heures, la règle de départ propose de vendre l’euro contre le dollar. Le filtre refuse. À neuf heures, le cours a baissé. Le portefeuille n’a rien gagné, mais le modèle vient de recevoir un exemple de vente qui aurait été profitable avant frais. Si l’on conservait uniquement les ordres exécutés, comment le filtre pourrait-il apprendre de ses refus ?

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture).

Suivez [une plage horaire](#objectif--séparer-le-sens-de-lordre-et-la-décision-de-le-prendre) de son ouverture à sa clôture. Comparez ensuite [les deux conventions de sens](#mesures--inverser-les-ordres-sur-les-mêmes-cours). Les paramètres permettent de passer de la règle seule au filtrage, puis à une taille variable.

## Objectif — Séparer le sens de l’ordre et la décision de le prendre

Du lundi au vendredi, la stratégie primaire vend EUR/USD de 3 h à 9 h et l’achète de 11 h à 15 h. Elle solde la position à la fin de chaque plage. [Le programme](main.py) utilise `time_rules.at` dans le fuseau de l’algorithme, par défaut celui de New York dans LEAN. Le [carnet](research.ipynb) découpe directement l’index des barres à la minute. Pour comparer les entrées, vérifiez l’heure de la première et de la dernière barre, surtout autour des changements d’heure.

À l’ouverture, seize variables décrivent les rendements et volatilités récents, le sens de l’ordre, le jour de la semaine et l’historique des succès de la règle primaire. À la clôture, le programme calcule le rendement entre les deux prix, signé selon le sens prévu. Un résultat strictement positif donne la classe 1. Cette réponse mesure le **gain brut hypothétique** de la règle, même quand le portefeuille est resté à l’écart. Les coûts d’exécution interviennent dans le bilan des positions réellement prises.

C’est le principe du méta-étiquetage. Une première règle choisit le sens. Un second modèle, ici un gradient boosting d’arbres, estime la probabilité de réussite de cette décision. Après cinq jours de mise en route des données, le filtre doit encore observer au moins 120 plages closes avant de pouvoir autoriser un ordre. Les plages dépourvues d’historique exploitable sont ignorées.

## Mesures — Inverser les ordres sur les mêmes cours

Du 1er octobre 2021 au 31 janvier 2023, le carnet conserve 494 241 barres et construit 690 plages d’au moins soixante observations. La règle primaire gagne sur 52 % des plages, avec un gain moyen de 0,51 point de base par plage. Inverser systématiquement les deux ordres change le signe de chaque rendement brut. C’est pourquoi les deux Sharpe de départ sont exactement opposés.

| Sens de la première puis de la seconde plage | Sharpe primaire | Sharpe du filtre, moyenne ± écart-type | Valeur p unilatérale |
|---|---:|---:|---:|
| Vente puis achat, réglage par défaut | 0,364 | 0,174 ± 0,336 | 0,6310 |
| Achat puis vente, convention de l’article | −0,364 | −0,131 ± 0,294 | 0,3539 |

Le carnet annualise les rendements par plage sur la base de 504 plages par an. Il en évalue 689 avec les variables disponibles et compte un rendement nul en cas de refus. Avec la graine 0, le filtre par défaut accepte 320 occasions et atteint 0,675 de Sharpe. Les graines 1, 7 et 42 donnent des valeurs proches de zéro. Le test compare les rendements moyens des quatre simulations à ceux de la règle sur les plages correspondantes. Le verdict enregistré est **`NO BEATS`** dans les deux sens.

<details>
<summary>Distinguer les prix du carnet, les ordres du moteur et la référence du livre</summary>

Le chapitre 8, exemple 2 de *Hands-On AI Trading*, annonce un Sharpe de 0,88 pour la règle seule et de 1,29 après correction, soit une hausse de 0,41. La référence utilise un autre flux de cotations et plus de cent prédicteurs. Le [tableau de comparaison du chapitre](../../BOOK_MAPPING.md) situe la fin de la fenêtre de référence au 15 janvier 2023.

Pour la règle seule sur cette fenêtre, la simulation du moteur donne −0,976 de Sharpe, puis −0,143 en simulant les transactions au milieu de la fourchette achat-vente. Avec ce dernier mode d’exécution, avancer les plages d’une heure donne 0,300 et les retarder d’une heure donne 0,559. C’est une mesure de sensibilité à l’horodatage. Choisir l’heure la plus favorable après avoir examiné ces résultats demanderait une nouvelle période de validation.

La [matrice des simulations courtes et longues](https://github.com/jsboige/CoursIA/pull/19052) distingue aussi les essais 2018–2026. Le projet Cloud `30800636` a auparavant servi à une expérience sur SPY, TLT et GLD. Son Sharpe de −0,151 concernait cette autre stratégie.

</details>

## Fichiers

Dans [main.py](main.py), suivez `_make_entry`, `_meta_decision` puis `_make_exit`. Le [carnet de recherche](research.ipynb) conserve les résultats par graine et distingue les rendements de toutes les plages de ceux des seules positions ouvertes.

## Références

Pour approfondir, voir *Intraday Patterns in FX Returns and Order Flow* (2012) et le chapitre 3 de *Advances in Financial Machine Learning* (2018).

## Exécution

Avec [LEAN et les données à la minute sur EUR/USD](../../GETTING-STARTED.md), lancez depuis la racine du dépôt la commande suivante.

```bash
lean backtest "MyIA.AI.Notebooks/QuantConnect/projects/Corrective-AI"
```

| Paramètre | Défaut | Rôle |
|---|---|---|
| `start` / `end` | 2021-10-01 / 2023-01-31 | fenêtre (format `YYYY-MM-DD`) |
| `use_meta` | `true` | `false` = règle primaire seule |
| `threshold` | `0.5` | seuil de probabilité (`filter`) |
| `seed` | `0` | graine du sous-échantillonnage des arbres |
| `retrain_days` | `21` | cadence de réentraînement chronologique |
| `min_train` | `120` | fenêtres passées minimales avant le premier ordre filtré |
| `sizing` | `filter` | `filter` ou `scale` |
| `swap_sides` | `false` | avec `true`, achat puis vente |

Essayez une probabilité de 0,60 avec `threshold=0.7`. Le mode `filter` refuse l’ordre. Le mode `scale` utilise son propre seuil de 0,50 et retient 20 % du capital. Il calcule deux fois la probabilité moins un et borne ce poids entre 5 % et 100 % pour les ordres acceptés.

[Retrouver les projets](../README.md) · [Comparer un autre usage des probabilités](../Gaussian-Direction-Classifier/README.md)
