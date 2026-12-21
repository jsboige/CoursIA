# Apprendre sur les cours du Bitcoin — Quelle journée le modèle prédit-il ?

[↑ Cours de trading quantitatif](../../README.md) · [Ouvrir le programme](main.py)

Le cours valait 100 hier. Il clôture aujourd’hui à 102. Si vous donnez au modèle le rendement de +2 % et lui demandez si le cours a progressé aujourd’hui, il possède déjà la réponse. Vous pouvez aussi lui demander dès maintenant si la hausse va se poursuivre demain. Pour vérifier cette prévision, il faudra attendre une observation de plus.

Cette différence d’une journée change le sens de toute l’expérience. Le gabarit permet de suivre le chemin d’une observation à travers une forêt aléatoire, de comprendre ce que mesure le score affiché et de préparer une évaluation où la réponse est encore inconnue au moment de la décision.

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture).

- **Pour repérer la fuite d’information**, retrouvez le même rendement parmi les entrées et dans la définition de la cible.
- **Pour refaire l’exercice**, utilisez trois clôtures fictives et datez chaque exemple d’apprentissage.
- **Pour comparer les essais**, contrôlez la période d’entraînement et l’origine du modèle chargé au démarrage.

## Parcours principal — Découverte

| Étape dans [main.py](main.py) | Ce qu'on y apprend |
|---|---|
| `Initialize` | Suivre BTCUSDT à la journée, préparer les indicateurs et rechercher un modèle sauvegardé. |
| `BuildFeatures` | Décrire la clôture avec quatre valeurs numériques calculées à partir des prix. |
| `OnData` | Former un exemple, le conserver dans une fenêtre glissante et traduire la classe prédite en décision de portefeuille. |
| `TrainModel` | Ajuster une forêt de 100 arbres de profondeur maximale 5, puis mesurer son exactitude sur les observations utilisées pour l’ajustement. |
| `RetrainModel` et `SaveModel` | Planifier un nouvel apprentissage en début de mois et conserver le modèle pour une utilisation ultérieure. |

Le vecteur d’entrée commence par le rapport du prix à sa moyenne simple sur 20 jours. Viennent ensuite le RSI à 14 périodes divisé par 100, le rapport des moyennes exponentielles à 10 et 50 périodes et le rendement depuis la clôture précédente.

La ligne `label = 1 if features[-1] > 0 else 0` donne la classe 1 quand cette dernière valeur est positive. Elle donne 0 quand le cours baisse ou reste inchangé. Pour retrouver la classe du jour, une simple comparaison à zéro suffit déjà. La forêt peut apprendre cette règle sans rien découvrir sur la clôture suivante.

## Approfondissements — Dater les exemples

Supposons que les indicateurs aient déjà tout l’historique nécessaire. Concentrons-nous sur les dernières observations.

| Jour | Clôture | Rendement disponible à la clôture | Classe du code actuel | Classe du lendemain, connue après coup |
|---|---:|---:|---:|---:|
| Lundi | 100 | Non fourni | — | 1 |
| Mardi | 102 | +2,00 % | 1 | 0 |
| Mercredi | 99 | −2,94 % | 0 | Inconnue |

Dans la version à horizon d’un jour, les caractéristiques du mardi reçoivent la classe 0 quand la clôture du mercredi devient disponible. Le mercredi, on peut donc compléter l’exemple du mardi et produire une prévision pour jeudi. On ne peut pas encore noter cette dernière.

```python
clotures = [100, 102, 99]
for jour in range(1, len(clotures) - 1):
    rendement = clotures[jour] / clotures[jour - 1] - 1
    classe_actuelle = int(rendement > 0)
    cible_suivante = int(clotures[jour + 1] > clotures[jour])
    print(f"{rendement:.2%}", classe_actuelle, cible_suivante)
```

Le résultat `2.00% 1 0` résume le décalage. Le code de cet exercice reconstitue les cibles après coup. Dans une simulation chronologique, gardez le dernier vecteur en attente jusqu’à ce que sa cible soit observable.

## Installation — Repartir d’un modèle daté

L’exemple précédent utilise uniquement Python. Pour simuler le programme complet, préparez un projet Python LEAN avec NumPy, scikit-learn et les prix quotidiens de BTCUSDT. Le programme demande la période du 1er janvier 2022 au 31 décembre 2024 et 10 000 USDT sur un compte au comptant.

Pendant les 60 observations de préchauffage, le programme actualise la clôture précédente. Il commence à remplir les listes d’apprentissage après le préchauffage, une fois les indicateurs prêts. En l’absence de modèle sauvegardé, il attend au moins 50 exemples avant le premier ajustement. Les listes conservent ensuite au plus 252 observations.

Le stockage `ObjectStore` utilise la clé `advanced_ml_model.pkl`. Pour un essai indépendant, choisissez une clé neuve dans une copie du projet. Si vous reprenez un modèle, vérifiez sa provenance et la date de sa dernière observation avant de le charger. Un modèle entraîné à la fin d’une simulation antérieure peut avoir déjà vu les dates du nouvel essai. Ne chargez que des fichiers `pickle` de confiance.

## Pour aller plus loin — Recherche

Le journal d’entraînement affiche `model.score(X, y)` sur les données qui ont servi à ajuster les arbres. Même après décalage de la cible, ce score reste une mesure d’apprentissage. Le dossier ne fournit aucune performance hors échantillon.

Réservez un mois entier, ajustez le modèle sur les seuls exemples dont la cible est connue avant ce mois et conservez chaque prévision avant de lire la clôture suivante. Faites avancer la fenêtre puis comparez les prévisions à une règle simple, par exemple répéter le signe du dernier rendement. Pour évaluer le portefeuille, précisez aussi le premier prix auquel une décision calculée après la clôture peut être exécutée et incluez les frais.

## Ressources — Tous niveaux

- Le [cours de classification supervisée](../../../Python/QC-Py-19-ML-Supervised-Classification-Python.ipynb) développe l’apprentissage par forêt aléatoire et la comparaison de modèles.
- Le [projet sur le momentum sectoriel](../../examples/Sector-Momentum/README.md) permet de retrouver le même problème de calendrier avec une fréquence hebdomadaire et une autre règle de décision.
