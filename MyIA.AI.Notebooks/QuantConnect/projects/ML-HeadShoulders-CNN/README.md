# ML-HeadShoulders-CNN — Repérer une tête-épaules sur USD/CAD avec un réseau convolutif

Ce projet LEAN reprend l'exemple 17 du chapitre 6 de *Hands-On AI Trading* (HandsOn Ex17). Un réseau convolutif Keras, entraîné sur des courbes synthétiques, cherche une figure tête-épaules dans les cours journaliers USD/CAD et vend quand son score dépasse 0,5, puis rachète dix jours civils plus tard. Sur les cotations de 2015 à 2023, le [carnet de recherche](research.ipynb) ne retient que trois ventes à ce seuil, et aucun seuil candidat ne remplit ses trois conditions de validation.

**Classe d'actifs :** Forex (USDCAD)
**Cloud project ID :** aucun (exécution locale)

## De la figure reconnue à la vente

Sur quatre cents courbes artificielles, le réseau se trompe une seule fois. Sur près de neuf ans de cotations USD/CAD, le même seuil ne laisse au carnet que trois ventes sans chevauchement. Comment passe-t-on d’un résultat aussi net en laboratoire à si peu d’occasions de vérifier l’hypothèse sur le marché ?

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture).

Commencez par [fabriquer la figure](#objectif--reconnaître-une-forme-à-plusieurs-échelles). Suivez ensuite [les détections jusqu’aux ventes](#mesures--de-sept-jours-détectés-à-trois-ventes) pour voir comment le protocole change le nombre d’observations.

## Description

CNN Keras pour la détection de figure tête-épaules sur USDCAD. `main.py` charge le modèle pré-entraîné depuis l'Object Store, sous la clé `head-and-shoulders-model.keras`. S'il n'y est pas, l'algorithme entraîne au démarrage un CNN de même architecture que celui de research.ipynb, sur 2 000 courbes synthétiques générées de la même façon, en vingt époques au lieu de trente (`_train_synthetic_model`, [main.py](main.py)). Les deux réseaux diffèrent donc par leur initialisation et leur durée d'apprentissage, pas par leur forme.

## Objectif — Reconnaître une forme à plusieurs échelles

Une tête-épaules dessine trois sommets, celui du milieu plus haut que les deux autres. Le [carnet](research.ipynb) génère mille variantes de cette forme et mille marches aléatoires. Chaque trajectoire est ramenée à vingt-cinq points, centrée puis divisée par son écart-type. Ce traitement permet de comparer des mouvements de même forme malgré des niveaux de cours et des amplitudes différents.

Deux couches de convolution à une dimension, de seize puis trente-deux filtres, cherchent des motifs locaux. Une couche dense les combine et une sortie sigmoïde donne un score. Après trente époques, l’exactitude atteint **99,75 %** sur les 20 % de courbes synthétiques mises de côté. Le carnet a aussi utilisé ces courbes pour suivre la validation pendant l’apprentissage.

Sur le marché, la durée d’une figure est inconnue. Le programme examine donc plusieurs fenêtres se terminant à la même date. Avec une longueur minimale de 25, un pas de 10 et une borne supérieure de 100, il examine huit longueurs, de 25 à **95** observations. La fonction `downsample` garde les extrémités et résume l’intérieur avant la standardisation. Sur une fenêtre parfaitement constante, l’écart-type serait nul. Vérifiez ce point avant de soumettre vos propres séries au réseau.

## Mesures — De sept jours détectés à trois ventes

Du 21 avril 2015 au 29 décembre 2023, le carnet examine 21 696 fenêtres sur 2 712 journées USD/CAD. Seules 0,03 % des fenêtres franchissent le seuil de 0,5. En gardant le score maximal de chaque journée, il reste sept dates. Le carnet simule une vente, attend dix jours civils avant d’en autoriser une autre et déduit deux points de base par aller-retour.

| Règle du carnet | Ventes évaluées | Gain net moyen par vente | Statistique t |
|---|---:|---:|---:|
| Score supérieur à 0,5 | 3 | +0,932 % | 1,28 |
| 1 % des jours les mieux classés | 13 | −0,058 % | −0,15 |
| 5 % des jours les mieux classés | 46 | +0,134 % | 0,70 |
| 10 % des jours les mieux classés | 81 | −0,005 % | −0,04 |
| Vente systématique tous les dix jours | 302 | −0,054 % | −0,77 |

Le carnet demande au moins trente ventes, une statistique t supérieure à deux et une moyenne positive de chaque côté du 1er juillet 2019. Aucun seuil candidat ne remplit les trois conditions. Les seuils par quantile sont calculés sur l’ensemble de la période. Ils servent à explorer la rareté des signaux. Pour les tester sur de nouvelles dates, il faudrait les fixer à l’avance.

<details>
<summary>Pourquoi le moteur peut-il envoyer d’autres ordres ?</summary>

Dans [main.py](main.py), chaque fenêtre au-dessus du seuil ajoute 10 000 unités à vendre. Deux longueurs reconnues le même jour déclenchent un seul ordre de vente de 20 000 unités. Le programme prévoit le rachat dix jours civils plus tard et peut ouvrir entre-temps d’autres positions. À la sortie, il divise le montant en dollars canadiens reçu à la vente par le cours vendeur du moment, puis arrondit le résultat. La quantité rachetée peut donc différer de la quantité vendue.

Le [rejeu de l’exemple 17 du chapitre 6](../../BOOK_MAPPING.md) de *Hands-On AI Trading* couvre le 1er janvier 2019 au 1er avril 2024 avec le modèle du carnet chargé dans l’Object Store. Le relevé indique huit ordres, un profit net de 0,063 %, un rendement annualisé de 0,012 %, un recul maximal de 0,3 % et un Sharpe de −25,3. L’accord avec le livre porte sur le signe du profit. Un gain aussi faible sur aussi peu d’ordres reste difficile à interpréter.

</details>

## Paramètres de l'algorithme LEAN

| Paramètre | Valeur |
|----------|--------|
| Modèle | CNN Keras (détection de figure) : deux convolutions 1D de 16 et 32 filtres, une couche dense de 32 unités, une sortie sigmoïde |
| Univers | USDCAD, barres journalières, courtier OANDA sur compte à marge |
| Rééquilibrage | piloté par les figures : vente à chaque détection, rachat dix jours civils plus tard (`holding_period`) |
| Fenêtres examinées | de 25 à 95 cours (`max_size` 100, `step_size` 10), ramenées à 25 points |
| Seuil de confiance | 0,5 (`confidence_threshold`) |
| Période et capital | 2015-01-01 → 2024-01-01, 100 000 dollars |

## Fichiers

- main.py - Stratégie (v1.0, CNN de figures)
- research.ipynb - Labellisation des figures et entraînement du CNN
- head-and-shoulders-model.keras - Modèle CNN entraîné par research.ipynb, à déposer dans l'Object Store pour que main.py l'utilise
- README.en.md - version anglaise de ce README

Le [carnet de recherche](research.ipynb) contient le générateur, l’apprentissage et les diagnostics sur cours réels. Le fichier [head-and-shoulders-model.keras](head-and-shoulders-model.keras) contient le réseau entraîné. [Le programme LEAN](main.py) gère les longueurs de fenêtre, le cumul des quantités et les sorties.

## Exécution

**Lean CLI :** `lean backtest "MyIA.AI.Notebooks/QuantConnect/projects/ML-HeadShoulders-CNN"`
**QC Cloud :** aucun identifiant de projet n'est enregistré pour ce dossier. Copier les fichiers dans un nouveau projet QC Cloud pour exécuter, puis y déposer le modèle dans l'Object Store.

Avec [LEAN et les données journalières USD/CAD](../../GETTING-STARTED.md), lancez depuis la racine du dépôt la commande suivante.

```bash
lean backtest "MyIA.AI.Notebooks/QuantConnect/projects/ML-HeadShoulders-CNN"
```

Pour utiliser le réseau du carnet, déposez le fichier dans l’Object Store sous la clé `head-and-shoulders-model.keras`. La seule présence du fichier dans le dossier ne suffit pas. Si la clé manque, le programme entraîne un réseau de même architecture sur autant d’exemples synthétiques, avec une autre initialisation et vingt époques au lieu de trente. Repérez dans le journal quel modèle a servi avant de comparer les résultats.

La simulation par défaut s’étend du 1er janvier 2015 au 1er janvier 2024. Conservez `max_size=100`, `step_size=10` et `holding_period=10` si vous souhaitez isoler l’effet de `confidence_threshold`.

## Références

- Hands-On AI Trading, Section 06, Exemple 17
- [Correspondance avec le livre](../../BOOK_MAPPING.md) : exemple 17 du chapitre 6 et son rejeu

[Retrouver les projets](../README.md) · [Étudier les convolutions sur des barres de marché](../ML-Temporal-CNN/README.md)
