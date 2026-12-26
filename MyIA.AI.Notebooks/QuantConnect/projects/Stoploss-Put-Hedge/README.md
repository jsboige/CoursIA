# Couvrir une position par un put — quand l’assurance prend-elle effet ?

[↑ Projets QuantConnect](../README.md) · [Stop fixe](../Stoploss-Benchmark-FixedPercentage/README.md) · [Stop appris](../Stoploss-Volatility-ML/README.md)

Le modèle prévoit un plus bas de 98 dollars pour la semaine. Un ordre stop peut déclencher une vente à l’approche de ce prix. Avec un put, le portefeuille paie une prime pour obtenir le droit de vendre à un prix convenu. Si le titre se reprend, il peut conserver ses actions et laisser expirer l’option.

Reste une question très concrète. **Que possède le portefeuille quand aucune option cotée ne satisfait la règle ?** La réponse dépend de l’endroit où le programme achète les actions.

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture). Pour suivre un exemple chiffré, [choisissez un prix d’exercice](#objectif--choisir-un-contrat). Pour vérifier que la position est couverte, [lisez les branches du programme](#exécution--suivre-les-deux-ordres). Pour comparer le coût des solutions, [examinez les résultats](#résultats-et-sources).

## Objectif — choisir un contrat

Dans le [programme de simulation](main.py), la régression Lasso estime le rendement entre une ouverture et le plus bas de six barres quotidiennes. L’algorithme applique cette prévision au cours d’ouverture de KO. C’est le même calcul que dans le [projet de stop appris](../Stoploss-Volatility-ML/README.md). Le commentaire du programme le place en troisième variante de l’exemple 08 du chapitre 06, notée 06/08/03, la partie 3, et titrée *ML Put Option Hedge*, et renvoie à 06/08/02 pour la régression.

Le programme examine les options de vente, échéances hebdomadaires incluses, qui expirent dans les sept jours. Le filtre va jusqu’à vingt niveaux de prix d’exercice sous le cours du titre. Pour chaque put, il ajoute au plus bas prédit le prix demandé par le vendeur (`ask`). Le prix d’exercice doit être **strictement inférieur** à cette somme.

| Prix d’exercice | Prix demandé par action | Comparaison avec le seuil | Ce qu'on y apprend |
|---|---:|---|---|
| 97,00 | 0,50 | 97,00 < 98,50 | Le contrat est admissible. |
| 98,00 | 0,60 | 98,00 < 98,60 | C’est le prix d’exercice le plus élevé parmi les contrats admissibles. |
| 99,00 | 1,00 | 99,00 = 99,00 | L’égalité suffit à exclure le contrat. |

Avec 250 actions, la division entière par 100 donne deux contrats. Pour des contrats standards de 100 actions, 50 actions restent exposées. Au prix demandé de 0,60 dollar par action, la prime indicative serait de 120 dollars avant frais. L’ordre est au marché et son prix d’exécution peut différer.

## Approfondissements — Licence et Master

### Exécution — suivre les deux ordres

Dans [`main.py`](main.py), deux minutes après la première ouverture de la semaine, `_enter` réajuste le modèle si au moins dix observations sont étiquetées. Il utilise la volatilité réalisée de SPY, l’amplitude vraie moyenne de KO et la dispersion de ses cours de clôture. L’indicateur de marché remplace la volatilité implicite du VIX dans cette adaptation. Les facteurs sont stockés en listes. Ce sont des listes Python, là où le livre utilise un `DataFrame`. Dans le livre, le VIX arrive par `add_data(CBOE, "VIX")` ; cette donnée n’est pas servie sur QC Cloud, d’où le remplacement. Les deux autres facteurs, ATR et StdDev, sont inchangés.

### Structure de la décision

L’achat du titre se trouve **dans la boucle des chaînes d’options**, avant la sélection du contrat. Si aucune chaîne n’est transmise, la boucle ne passe aucun ordre. Si une chaîne est transmise mais qu’aucun put ne convient, les actions ont déjà été demandées. Le programme écrit alors un message dans le journal et laisse la position sans couverture. Le livre, lui, planterait sur `sorted()[-1]`. Avec un candidat admissible, vérifiez encore dans le journal que les deux ordres ont été exécutés.

Trente minutes avant la première ouverture de la semaine suivante, `_liquidate_if_possible` demande la liquidation du sous-jacent et celle des options sans ordre en cours. L’exercice ou l’expiration d’une option peut avoir changé la position entre-temps. Retracez les quantités détenues avant de comparer ce calendrier à la sortie du stop appris, programmée en fin de semaine.

Pour simuler la stratégie depuis la racine du dépôt, il faut [configurer LEAN](../../GETTING-STARTED.md) et disposer des historiques des actions et des options.

```bash
lean backtest "MyIA.AI.Notebooks/QuantConnect/projects/Stoploss-Put-Hedge"
```

Sur QC Cloud, la chaîne d’appels de l’API est `create_project`, puis `create_compile` et `create_backtest`.

### Résultats et sources

Le projet Cloud `37363274` rapporte la simulation `8a888b7e86262a8b763a07162c89f978` du 31 décembre 2018 au 1er avril 2024. Le capital initial est de 100 000 dollars. Les prix de KO sont bruts (`RAW`) et les frais passent par le modèle de courtage IBKR sur marge. Ils viennent de `set_brokerage_model` ; le livre pose `InteractiveBrokersFeeModel` par un security initializer.

| Sharpe | Rendement annualisé | Baisse maximale | Profit net | Ordres | Frais | Sharpe probabiliste |
|---:|---:|---:|---:|---:|---:|---:|
| 0,033 | 2,52 % | 23,5 % | 14,0 % | 1 091 | 8 208 dollars | 0,4 % |

Les frais du relevé et les primes des options sont deux postes distincts. Pour attribuer un écart de performance à la couverture, il faudrait aussi identifier les semaines sans put, mesurer la fraction d’actions couverte et aligner les horaires de sortie.

Un Sharpe faiblement positif sur cinq ans n’est pas un avantage établi ; le PSR, lui, se lit contre un Sharpe de 1 ([lire le PSR](../../../../docs/qc/qc-comparative-backtests.md#lire-le-psr)). À 0,4 %, un Sharpe effectif supérieur à 1 est très improbable ; ce chiffre ne dit pas que le Sharpe est nul.

### Sources de la comparaison

La [comparaison des variantes 08/01 à 08/03](../../BOOK_MAPPING.md) renvoie au chapitre 06 de *Hands-On AI Trading*, version `e025f21` des exemples. Le livre ne donne aucun résultat chiffré pour la troisième variante. Cette simulation documente les choix du portage. Le dépôt des exemples est [QuantConnect/HandsOnAITradingBook](https://github.com/QuantConnect/HandsOnAITradingBook). La table des rejeux donne à cette variante le verdict `NON COMPARABLE` ; la ligne 08/01 porte aussi la mesure jumelle du mode `fixed` de [Stoploss-Volatility-ML](../Stoploss-Volatility-ML/README.md). La mesure de cette couverture par put est rattachée à #18960.
