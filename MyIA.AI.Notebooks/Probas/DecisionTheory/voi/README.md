# Valeur de l’information — Combien payer pour un test avant de forer ?

[↑ Théorie de la décision](../README.md) · [Calcul avec Infer.NET](../DecInfer/DecInfer-05-Value-Information-CSharp.ipynb) · [Simulation avec PyMC](../DecPyMC/DecPyMC-05-Value-Information-Python.ipynb)

Une société vous propose 200 000 € pour un terrain. Si vous forez, vous gagnerez 1 500 000 € en présence de pétrole et perdrez 500 000 € dans le cas contraire. Vous estimez à 30 % la probabilité d’en trouver. Avant de répondre, achèteriez-vous un test sismique à 60 000 € ?

Le test vaut quelque chose dans la mesure où vous pouvez encore changer d’avis. Ce dossier vous propose de chiffrer cette liberté de choix, puis de vérifier le calcul par inférence, par simulation et par arithmétique exacte.

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture).

- **Pour prendre la décision**, calculez le gain attendu avant et après le signal.
- **Pour lire les résultats**, comparez les deux moteurs sur le même fichier JSON, puis recommencez avec un signal indépendant du sous-sol.
- **Pour reproduire la comparaison**, partez du calcul exact avant d’interpréter l’écart d’échantillonnage.

## Parcours principal — Découverte

| Étape | Support | Ce qu'on y apprend | Valeur à retrouver |
|---|---|---|---|
| Choisir maintenant | [Contrat de forage](problems/forage-petrolier.json) | Comparer les gains des deux actions avec les probabilités initiales. | 200 000 € en vendant. |
| Observer puis choisir | [Calcul dans DecInfer 05](../DecInfer/DecInfer-05-Value-Information-CSharp.ipynb) | Calculer la probabilité du signal et choisir une action pour chaque réponse. | 453 000 € avant paiement du test. |
| Remplacer le signal | [Contrôle non informatif](problems/forage-non-informatif.json) | Séparer la fréquence d’une réponse de son utilité pour décider. | Aucun gain brut. |
| Comparer | [Résultats enregistrés](comparison.json) et [annexe D de DecPyMC 05](../DecPyMC/DecPyMC-05-Value-Information-Python.ipynb) | Distinguer une valeur exacte d’une estimation sur des tirages. | La même décision dans les deux moteurs. |

### Sans test, puis avec un test parfait

Forer tout de suite rapporte en espérance `0,3 × 1 500 000 − 0,7 × 500 000 = 100 000 €`. La vente rapporte le double à coup sûr. Si vous connaissiez parfaitement le sous-sol, vous foreriez seulement en présence de pétrole. L’espérance monterait à `0,3 × 1 500 000 + 0,7 × 200 000 = 590 000 €`.

La différence avec la meilleure décision immédiate donne la **valeur espérée de l’information parfaite** (EVPI), soit 390 000 €. C’est un plafond pour la valeur brute d’un test imparfait dans ce problème.

### Un résultat positif change la décision

Dans le contrat, `likelihood[signal][état]` donne la probabilité d’une réponse sachant l’état du sous-sol. Le test est positif dans 90 % des cas avec pétrole et dans 20 % des cas sans pétrole. Sur cent terrains de même profil, on s’attend donc à 27 vrais positifs et 14 faux positifs.

| Signal | Probabilité du signal | Probabilité de pétrole après le signal | Meilleure action |
|---|---:|---:|---|
| Positif | 0,41 | 27/41 | Forer, pour environ 817 073 € en espérance. |
| Négatif | 0,59 | 3/59 | Vendre pour 200 000 €. |

En tenant compte de la fréquence des deux réponses, la stratégie rapporte en moyenne 453 000 € avant frais. Sa **valeur espérée de l’information apportée par le test** (EVSI brute) est donc de 253 000 € par rapport à la vente immédiate. Après paiement des 60 000 €, le gain net attendu est de **193 000 €**.

Reprenez maintenant le contrôle non informatif. Le résultat est positif une fois sur deux dans chaque état. Quelle que soit sa réponse, la probabilité de pétrole reste de 30 %. Vous vendez toujours le terrain et le test vous coûte 60 000 € pour rien.

## Installation — Refaire d’abord le calcul exact

Dans ce dossier, l’[adaptateur vers Lean](lean_voi_adapter.py) lit le JSON en fractions exactes. Avec Python, vous pouvez calculer les valeurs de référence, puis examiner le code Lean produit pour les mêmes données.

```bash
python lean_voi_adapter.py problems/*.json
python lean_voi_adapter.py problems/*.json --emit
```

Pour le cas informatif, les poids joints sont 27, 3, 14 et 56 pour une masse totale de 100. Les utilités sont déjà entières. L’adaptateur affiche déjà la valeur en euros. Pour la retrouver à partir du nombre entier indiqué entre parenthèses après `Lean`, divisez cet entier par 100. Plus généralement, le programme distingue l’échelle des probabilités de celle des utilités et applique leur produit au coût. Le [module de vérification en Lean](../../../GameTheory/lean_game_defs_ext/Bayesian/VoiBench.lean) contient les instances correspondantes.

Pour exécuter les deux moteurs, prévoyez Python avec PyMC et pytest, ainsi que le SDK .NET 9 et les dépendances du [projet C#](InferNetVoi/InferNetVoi.csproj). Travaillez sur une copie de l’arborescence si vous souhaitez conserver les résultats fournis. Le programme construit le projet et réécrit `comparison.json` ainsi que les sorties intermédiaires.

```bash
python -m pytest tests/ -q
python run_comparison.py
```

## Approfondissements — Expliquer deux écarts de nature différente

**Le coût change.** Le premier exemple de DecInfer 05 paie le test 50 000 € et affiche un gain net de 203 000 €. Le contrat de ce dossier en paie 60 000 €. L’écart de 10 000 € s’explique avant même de choisir un moteur. Dans DecPyMC 05, l’annexe D reprend le contrat de forage commun. Les gains du scénario principal diffèrent.

**L’estimation varie.** L’[adaptateur C#](InferNetVoi/Program.cs) infère les probabilités du signal et les probabilités conditionnelles. Le [programme PyMC](pymc_voi.py) simule des paires état-signal, puis compte les états observés dans chaque groupe de réponses. La comparaison enregistrée donne 253 000 € et 252 796 € d’EVSI brute sur le cas informatif. Les 204 € d’écart appartiennent à cette exécution. Sur une copie du même contrat, un essai avec PyMC 5.23.0, 200 000 tirages et la graine 42 donne 251 937,50 € de gain brut. À 60 000 € le test, les deux estimations conduisent à observer. Pour comparer vos résultats, conservez aussi la version des bibliothèques.

Le [comparateur](run_comparison.py) accepte des écarts absolus allant jusqu’à 20 000 € pour les utilités et 0,01 pour les probabilités. Le plus grand écart de probabilité du fichier fourni vaut 0,001905 sur la fréquence du signal positif dans le contrôle non informatif. Relisez aussi le champ `decision`. Une petite erreur sur le gain peut changer le choix lorsque le prix demandé approche la valeur du test.

## Pour aller plus loin — Recherche

Portez le coût à 252 900 € sur une copie du contrat. À partir des deux estimations brutes enregistrées, quelles décisions obtenez-vous avec la règle « observer si le gain net est strictement positif » ? Comment décideriez-vous du nombre de tirages à effectuer avant de rendre un avis si proche du seuil ?

## Ressources — Tous niveaux

- [Tests du contrat et du comparateur](tests/test_voi_contract_and_comparator.py)
- [Contrôles des valeurs exactes et des instances Lean](tests/test_lean_voi_adapter.py)
- [Quand un classement par espérance représente une préférence](../decision_theory_lean/README.md)
