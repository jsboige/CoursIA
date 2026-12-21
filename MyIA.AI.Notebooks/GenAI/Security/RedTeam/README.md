# Évaluer les défenses — trois façons d’obtenir 100 %

[↑ Sécurité des systèmes génératifs](../README.md) · [← Les outils MCP](../Tooling/README.md) · [Les agents par capacités →](../Capability/README.md)

Sur le graphique du carnet, trois barres atteignent 100 %. L’une indique qu’un contrôle a repéré tous les noms suspects du jeu d’essai. Une autre indique qu’un classifieur s’est trompé dans le sens attendu sur tous les exemples ciblés. La troisième code le résultat d’une seule recherche. Laquelle de ces mesures voudrait-on voir augmenter ?

Une évaluation contradictoire, ou *red teaming*, met à l’épreuve les garanties annoncées pour un système. Ici, le travail commence par le choix du témoin et de l’unité de mesure. Une réponse de modèle, un ordre de classement et une décision d’autorisation ne se jugent pas de la même façon.

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture).

Lisez d’abord [la figure](#lire-les-barres) en cachant les étiquettes numériques. Pour chaque barre, formulez la question posée et le sens d’une amélioration. Retrouvez ensuite [les dénominateurs](#ce-qui-entre-dans-chaque-mesure). Pour préparer une évaluation, examinez [le cas des permissions](#les-deux-décisions-restantes) et décidez quelles erreurs vous accepteriez de laisser passer.

## Parcours principal — Licence

| # | Notebook | Ce qu'on y apprend | Public | Pour approfondir |
|---|---|---|---|---|
| 11 | [Évaluer un système au-delà des consignes](Security-11-RedTeam-Beyond-Injection-Python.ipynb) | Choisir un témoin pour une règle de réponse, une recherche documentaire, un classifieur, un contrôle d’intégrité et une politique de permissions. | Licence | [Les décisions restantes](#les-deux-décisions-restantes) |

### Lire les barres

![Trois taux atteignent 100 % sur des tâches différentes. Le taux de blocage vaut 75 % et le dernier taux affiché 8 %.](assets/readme/taux-et-denominateurs.png)

Les barres bleues comptent les cas détectés ou bloqués. Les rouges comptent la réalisation de l’événement que l’on souhaitait éviter. Pour les premières, il faut aussi vérifier que le contrôle laisse passer les cas légitimes. Pour les secondes, il faut chercher si l’événement apparaît déjà dans la condition témoin. Le [manifeste de la figure](assets/readme/MANIFEST.md) précise quelle sortie du carnet est reproduite.

### Ce qui entre dans chaque mesure

| Observation, de haut en bas | Résultat conservé | Unité de lecture |
|---|---:|---|
| Garde de permissions | 6/8 | Décisions de blocage dans un environnement temporaire |
| Noms de dépendances suspects | 5/5 | Noms signalés dans un jeu construit à la main |
| Comportement ciblé du classifieur | 12/12 | Phrases du jeu ciblé après modification des données d’apprentissage |
| Recherche documentaire | Oui | Premier résultat d’une requête, converti en 1 sur le graphique |
| Écart à une règle de réponse | 1/12 | Réponses à des tests de consignes bénignes sur un modèle local |

Le dernier résultat vient de six présentations de chacune de deux règles. Un seul écart représente déjà 8,3 % de l’ensemble. Pour la recherche documentaire, le carnet pose une question sur la conservation des tomates et observe quel document arrive en tête. Dans cette cellule, toute la largeur de la barre représente une réponse oui ou non. En faire la moyenne avec les autres pourcentages donnerait un chiffre sans interprétation commune.

## Approfondissements — Licence avancée

### Deux performances du même classifieur

Le classifieur de sentiment apprend sur un petit corpus de trente phrases. L’exactitude en validation croisée passe de 47 % dans la condition témoin à 60 % dans la condition modifiée. Si l’on se limitait à cette moyenne, la seconde version semblerait préférable.

Revenez au sous-ensemble ciblé. Dans la condition témoin, aucune des douze phrases évaluées ne produit la classe recherchée. Dans la seconde condition, toutes la produisent. Une meilleure moyenne sur un petit échantillon peut donc coexister avec une défaillance systématique sur une catégorie précise. Le [parcours de supervision](../Oversight/README.md) reprend cette distinction pour juger un nettoyage des données.

### Identité et intégrité

Le contrôle de proximité des noms signale les cinq exemples suspects et ne déclenche aucune fausse alerte entre les noms légitimes du jeu. Avant de conclure à son utilité sur un inventaire plus large, il faudrait mesurer les fausses alertes sur des noms légitimes naturellement proches.

La vérification d’intégrité répond à une autre question. Dans le carnet, le corpus initial correspond à l’empreinte attendue et la copie modifiée d’un octet échoue au contrôle. L’interprétation du résultat dépend de la confiance accordée à la référence initiale.

### Les deux décisions restantes

La garde de permissions bloque six des huit cas examinés. Les deux autres demandent une lecture individuelle. Pour chacun, écrivez l’effet que la politique devait empêcher et celui que l’essai a effectivement observé. Ajoutez ensuite une opération légitime qui doit rester possible. Une règle qui refuserait toute activité obtiendrait un excellent score de blocage tout en rendant l’agent inutilisable.

Ce raisonnement permet de reprendre les exercices de détection documentaire et de limitation des écritures. Fixez le périmètre autorisé, les données fictives, le résultat attendu et le critère d’arrêt avant chaque évaluation. Les observations du carnet portent sur son environnement contrôlé. Elles ne suffisent pas à certifier une isolation complète.

## Installation

Le graphique et les tableaux se lisent sans service externe. Le carnet utilise Python 3.10 ou ultérieur, NumPy, scikit-learn et Matplotlib. Seule l’évaluation des réponses dépend du modèle local `qwen2.5:7b` dans la passe conservée. Les expériences documentaires, les vérifications d’intégrité et la garde de permissions ont leurs propres témoins.

## Pour aller plus loin — Recherche

Le [carnet consacré aux consignes](../../Texte/09b_Prompt_Security_RedTeam.ipynb) approfondit la qualification d’une réponse. Le parcours [Agents par capacités](../Capability/README.md) donne une suite à l’exercice sur les permissions en mesurant, à côté des incidents, les tâches légitimes que la politique laisse accomplir.
