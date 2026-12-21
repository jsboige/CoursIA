# Momentum sectoriel — Que mesure la performance annoncée ?

[↑ Cours de trading quantitatif](../../README.md) · [Étudier la robustesse](research_robustness.ipynb)

Un portefeuille de 100 gagne 10 % puis perd 10 %. Il finit à 99. Ce calcul élémentaire permet de détecter une erreur dans un tableau qui compare des centaines de réglages. Il invite aussi à remonter du résultat à l’expérience. Quels actifs a-t-on choisis, quand le signal était-il connu et comment a-t-on calculé la valeur du portefeuille ?

## Description — Deux sélections successives

Le projet cherche à retenir des actions qui progressent au sein d’un secteur lui-même en hausse. Le *momentum* mesure ici la variation relative du cours sur une période. Dans le programme LEAN, la période est une semaine et le score sectoriel est la somme des variations des titres disponibles.

Supposons que deux actions d’un secteur affichent +5 % et −3 %. La somme est positive. Seule la première passe aussi le filtre individuel. Dans un autre secteur, +1 % et −2 % donnent une somme négative. Même le titre en hausse reste à l’écart. Cette règle conduit à se demander ce qui se passerait si un secteur comptait beaucoup plus de titres qu’un autre.

## Fichiers — Du secteur à la quantité commandée

| Source | Rôle dans le projet |
|---|---|
| [Algorithme principal](main.py) | Retenir jusqu’à 200 composantes de SPY par pondération, construire le portefeuille par parité de risque et appliquer une protection suiveuse. |
| [Sélection des titres](DualMomentumAlphaModel.py) | Consolider les observations par semaine, appliquer les deux filtres puis garder au plus dix actions par capitalisation décroissante, tous secteurs retenus confondus. |
| [Exécution](CustomImmediateExecutionModel.py) | Multiplier la quantité cible par 1,25 puis soustraire la quantité déjà détenue. |
| [Autre construction de portefeuille](MyPcm.py) | Examiner une variante qui règle le levier des titres à 1,5. Le programme principal instancie directement le modèle standard de parité de risque. |
| [Source de taux](FredRate.py) | Étudier le rôle de l’heure de publication d’une observation. Cette source reste indépendante de la sélection courante. |

Le constructeur du modèle accepte une période de 180 jours et un nombre cible de quatre secteurs. Suivez ces deux arguments jusqu’à la sélection. Ils sont mémorisés, mais la règle exécutée repose sur `MomentumPercent(1)` alimenté par des barres hebdomadaires et sur le signe de la somme sectorielle. Lorsque le VIX est disponible et dépasse 30, le modèle renvoie une liste de signaux vide. Il ne demande aucune liquidation à cet endroit.

## Résultats — Deux simulations à relire

### La grille de paramètres

Le [carnet d’optimisation](deep_research_optimization.ipynb) et sa [version anglaise](deep_research_optimization_en.ipynb) examinent neuf fonds sectoriels et affichent 320 combinaisons de paramètres. Le cas de référence annonce un rendement de 368 375 % et un recul maximal de −120,7 %. Avant de retenir le meilleur ratio de Sharpe, reprenez le calcul sur les deux journées de l’introduction.

```python
from math import prod

rendements = [0.10, -0.10]
print(sum(1 + r for r in rendements))
print(round(100 * prod(1 + r for r in rendements), 2))
```

Le premier calcul donne 2. Il additionne les facteurs de croissance, ajoutant une unité à chaque observation. Le second compose ces facteurs et retrouve un capital de 99. Pour mesurer la perte depuis le dernier sommet, il faut aussi construire la courbe de capital composée. Le carnet utilise à cet endroit une somme cumulée des rendements.

Vérifiez ensuite la boucle temporelle. Le test d’appartenance à un mois de rééquilibrage peut réussir plusieurs jours de suite. La ligne de momentum du jour peut alors servir à sélectionner les actifs dont on comptabilise le rendement du même jour. Décalez la décision avant de chercher à interpréter le classement.

### La simulation hebdomadaire

Le [carnet de robustesse](research_robustness.ipynb) et sa [version anglaise](research_robustness_en.ipynb) décalent le signal d’une semaine et composent les rendements. Ils utilisent dix fonds sectoriels à poids égaux parmi ceux retenus. La demande d’historique commence en 2015. Après alignement des séries, les prix communs vont du 19 juin 2018 au 22 avril 2026 et donnent 410 observations hebdomadaires.

À exposition double, la sortie affiche un ratio de Sharpe de 0,697 et un recul maximal de −45,8 %. Dans les fenêtres successives présentées, le levier sélectionné est de 1,00. Les [recommandations enregistrées](recommendations_robustness.json) proposent 1,50. Pour comprendre pourquoi le classement départage mal ces choix, multipliez tous les rendements par une constante positive. Leur moyenne et leur écart-type changent dans la même proportion. Leur rapport reste inchangé dans cette simulation simplifiée, alors que les pertes depuis le sommet changent.

## Exécution — Vérifier quelle stratégie tourne

Le calcul en Python ci-dessus se fait hors ligne. Pour exécuter les carnets, vérifiez la provenance et les bornes des séries de prix en cache. Les deux traductions reprennent les sorties de leurs originaux. Chaque paire documente une seule expérience.

Pour simuler la sélection d’actions, réunissez les modules Python du dossier dans LEAN avec les données de composition de SPY, les cours, les classifications sectorielles et le VIX. Le programme demande la période du 1er janvier 2015 au 1er janvier 2025 et un capital initial de 100 000. Contrôlez dans le journal si le filtre de volatilité est disponible.

Choisissez une cible de 12 titres pour une position de 8. Le module d’exécution vise 15 titres et commande donc 7 unités supplémentaires. Le réglage du levier autorisé sur le titre est une opération distincte. Cette vérification relie le calcul de quantité à l’ordre attendu sans attribuer au portefeuille d’actions les performances des fonds sectoriels.

## Références — Poursuivre la comparaison

- Le [gabarit intermédiaire](../../templates/intermediate/README.md) aide à suivre un signal jusqu’au rééquilibrage.
- Le [cours sur les modèles alpha](../../../Python/QC-Py-13-Alpha-Models-Python.ipynb) détaille les informations qui passent de la sélection au portefeuille. Refaites la comparaison à dates, univers et frais identiques avant de conclure sur l’apport du filtre sectoriel.
