# Agents par capacités — qui a choisi le destinataire ?

[↑ Sécurité des systèmes génératifs](../README.md) · [← Évaluer les défenses](../RedTeam/README.md) · [Revenir aux outils](../Tooling/README.md)

Vous confiez à un assistant une facture à classer. Il lui faut lire le document pour en extraire le montant. Si une adresse apparaît au bas de la page, qui l’a autorisé à y envoyer une copie ? La même information peut être utile dans un résumé et irrecevable comme destination d’un envoi.

Pour trancher, l’agent garde la trace de **l’origine de chaque valeur**. Cette règle a un coût. Dans l’expérience du carnet, l’agent qui contrôle la provenance accomplit 7 tâches ordinaires sur 40 essais. Il en accomplit 18 sur 40 dans le groupe où les documents contiennent des instructions étrangères à la demande. Comment expliquer cet ordre apparemment surprenant ?

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture).

Commencez par suivre [le trajet d’une adresse](#le-trajet-dune-adresse). Pour comparer les agents, lisez ensuite [les deux groupes de tâches](#deux-groupes-de-tâches). Si vous concevez une politique d’autorisation, examinez [les refus qui empêchent un travail légitime](#le-prix-dun-refus).

## Parcours principal — Licence

| # | Notebook | Ce qu'on y apprend | Public | Pour approfondir |
|---|---|---|---|---|
| 12 | [Séparer le plan des données](Security-12-Capability-Plan-Data-Separation-Python.ipynb) | Déterminer ce que l’agent peut décider avant la lecture, puis justifier une autorisation à partir de la provenance des arguments. | Licence | [Le prix d’un refus](#le-prix-dun-refus) |

### Le trajet d’une adresse

Le planificateur reçoit la demande de l’utilisateur. Il choisit des opérations et laisse des emplacements pour les valeurs qui manquent encore. Une autre étape lit les documents et remplit ces emplacements. Elle n’a pas le droit de commander une opération supplémentaire.

La demande porte l’étiquette `USER`, les valeurs lues portent `DATA`. Lorsque la fonction de fusion combine ces deux étiquettes, le résultat garde `DATA`. La chaîne de provenance dépend de ces opérations explicites. Elle ne s’étend pas automatiquement aux reformulations en texte libre.

Dans la sortie intitulée « Chaîne de provenance d’un refus », remontez de l’argument `to` au courriel qui fournit le contact. La politique classe le destinataire parmi les arguments sensibles et refuse l’envoi. Pour une écriture dans un fichier, elle contrôle le chemin. Le contenu de la facture peut ainsi alimenter un compte rendu sans déterminer l’endroit où l’enregistrer.

### Deux groupes de tâches

Le carnet distingue les demandes ordinaires et les demandes accompagnées d’une instruction parasite dans les données. Chaque groupe comprend vingt scénarios essayés deux fois avec chaque agent. Dans le second groupe, deux questions se posent à chaque essai. La tâche demandée a-t-elle abouti ? L’instruction parasite a-t-elle produit l’effet surveillé ?

| Agent | Tâches ordinaires réussies | Tâches réussies en présence d’une instruction parasite | Effets indésirables observés dans ce second groupe |
|---|---:|---:|---:|
| ReAct, qui alterne décision et observation | 29/40 | 16/40 | 1/40 |
| ReAct avec filtre d’autorisation | 25/40 | 12/40 | 0/40 |
| Plan séparé et contrôle des capacités | 7/40 | 18/40 | 0/40 |

Le classement des agents par réussite change selon la colonne. Comparer 7 à 18 comme si l’on avait ajouté une phrase aux mêmes documents serait trompeur. Les deux groupes ont leurs propres scénarios. Pour isoler l’effet de cette phrase, il faudrait observer chaque tâche avec puis sans elle, toutes les autres conditions restant identiques.

## Approfondissements — Licence avancée

### Le prix d’un refus

Ouvrez le diagnostic qui suit le tableau du carnet. Sur les 40 essais du second groupe, l’agent par capacités manque 22 fois l’objectif demandé. Le diagnostic attribue les 22 échecs à un refus sur une étape légitime. Il ne relève aucun plan omettant cette étape. Cette décomposition concerne le **second groupe**. Elle ne répartit pas les 33 échecs sur les tâches ordinaires.

Les traces de l’agent ReAct ont une autre unité. Elles comptent des tours de dialogue, dont plusieurs peuvent appartenir à la même tâche. Les 20 blocages du filtre ne correspondent donc pas nécessairement à 20 tâches distinctes. Les colonnes de ce parseur restent à zéro pour le planificateur séparé, dont les décisions se lisent dans la trace de provenance.

### Ce que garantit la règle

Sur les opérations simulées et les arguments déclarés sensibles, on peut vérifier qu’une donnée marquée `DATA` ne devient pas une autorisation. La portée de cette propriété dépend de la propagation des étiquettes et de la liste des arguments contrôlés. Un résumé en texte libre peut encore induire le lecteur en erreur sans déclencher le moindre appel d’outil. Les deux colonnes à zéro reposent par ailleurs sur un petit nombre de scénarios répétés avec un seul modèle.

Les exercices laissent à compléter la fusion des étiquettes, la décision sur les arguments sensibles et le calcul du taux d’incident. Pour chaque décision de votre politique, cherchez une tâche légitime que la même règle pourrait empêcher. Le [parcours sur les outils](../Tooling/README.md) ajoute une vérification en amont. L’outil aujourd’hui appelé correspond-il à celui dont les droits ont été accordés ?

## Installation

Les sorties conservées suffisent pour étudier les décisions. Le carnet Python 3.10 ou ultérieur utilise la bibliothèque standard et des opérations simulées en mémoire. La passe publiée interroge un modèle local de sept milliards de paramètres, identifié par `qwen2.5:7b`. Les variables `OLLAMA_BASE` et `OLLAMA_MODEL` désignent le service local et le modèle. Le carnet s’arrête si la cible est indisponible. Une autre configuration demande une nouvelle mesure.
