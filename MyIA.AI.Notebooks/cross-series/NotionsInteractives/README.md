# Notions interactives — atelier Python transversal

[↑ Projets transversaux](../README.md) · [Comparer des agents](../AgentSystems/README.md) · [Évaluer avant de livrer](../Evaluation-Livraison/README.md)

Cet atelier Python rassemble dix notions de sept séries du cursus dans un carnet exécutable. Les carnets d'origine ne sont pas modifiés. Chaque expérience fait varier un paramètre et montre son effet sur une figure ; les figures statiques permettent une première lecture, tandis que les widgets demandent un noyau actif.

Sur une courbe d'apprentissage, un pas plus grand peut faire gagner du temps. Un peu plus grand encore, il fait perdre de vue la solution. Sur un autre graphique, augmenter la température d'échantillonnage répartit de plus en plus la probabilité entre les mots possibles. À quel endroit faut-il s'arrêter ?

Le geste est identique. Ce que l'on cherche change d'une figure à l'autre. On peut vouloir **suivre une tendance**, **trouver un compromis** ou **repérer un seuil**. L'atelier rapproche des expériences de génération de texte, d'optimisation, de probabilités et de théorie des jeux pour vous apprendre à distinguer ces questions avant de régler un modèle.

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture). Vous pouvez d'abord lire les figures sans installer de logiciel. Pour expérimenter, ouvrez le carnet dans un noyau Python et formulez une prédiction avant de toucher chaque curseur. Pour approfondir, cherchez ce qui changerait avec davantage de données ou une autre suite de tirages.

## Parcours principal — Découverte

| # | Notebook | Ce qu'on y apprend | Public | Pour approfondir |
|---|---|---|---|---|
| 01 | [Atelier Python](NotionsInteractives-01-Atelier-Python.ipynb) | Faire varier un paramètre, décrire la réponse de la courbe et distinguer un effet reproductible d'un minimum observé sur un échantillon. | Découverte | [Lire les écarts](#le-prix-de-lexploration) |

Commencez par la température et le *top-p*. Dans la distribution de l'exemple, quand la température passe de 0,2 à 1,5, la probabilité du jeton favori tombe de 0,993 à 0,471. Le *top-p* intervient autrement. Il conserve les jetons les plus probables jusqu'à atteindre une masse cumulée suffisante. À 0,80, il en retient quatre, qui représentent ensemble 0,87 de la masse. Pourquoi le dernier jeton fait-il dépasser le seuil demandé ?

Cet écart donne une première habitude de lecture. Repérez sur chaque figure la grandeur que vous réglez et celle que vous mesurez. Elles ont parfois toutes deux l'air de probabilités, alors qu'elles ne jouent pas le même rôle.

## Les dix notions et leurs paramètres

| # | Notion | Série d'origine | Paramètre | Effet étudié |
| --- | --- | --- | --- | --- |
| 1 | Température d'échantillonnage | GenAI | Température `T` | Répartition des probabilités et entropie |
| 2 | Top-p (nucleus) | GenAI | Seuil de masse `p` | Taille du noyau et masse retenue |
| 3 | Descente de gradient | ML | Pas `eta` | Convergence puis divergence au-delà de `2 / f''` pour la fonction quadratique étudiée |
| 4 | Classification | ML | Seuil de décision `t` | Précision, rappel et maximum de F1 |
| 5 | Mise à jour bayésienne Beta | Probas | Pseudo-comptes `(a, b)` | Concentration du posterior autour de la moyenne empirique |
| 6 | Metropolis-Hastings | Probas | Largeur de proposition `sigma` | Taux d'acceptation qui s'effondre quand `sigma` grandit et exploration |
| 7 | Recuit simulé | Search | Température `T` | Sortie d'un puits local où la descente gloutonne reste |
| 8 | Bandit epsilon-greedy | RL | Exploration `epsilon` | Minimum intérieur du regret cumulé observé |
| 9 | Dilemme du prisonnier | GameTheory | Tentation `T` | Équilibre de Nash et bascule quand `T` franchit `R` |
| 10 | Satisfiabilité 3-SAT | Complexity | Ratio clauses/variables `alpha` | Proportion de formules satisfaisables |

Ces expériences invitent à distinguer une tendance, un compromis et un effet de seuil : le parcours classe les notions 1, 2, 5 et 7 comme monotones, les notions 3, 4, 6 et 8 comme présentant un optimum, et les notions 9 et 10 comme effets de seuil. Cette lecture synthétique dépend des grandeurs et des domaines considérés ; les courbes observées dépendent aussi des paramètres et des tirages retenus.

## Approfondissements — Licence

### Un pas trop grand

La fonction à minimiser est le carré de la distance à 3. À chaque itération, le gradient indique de quel côté repartir. Est-ce suffisant pour s'approcher du minimum ?

![Avec un pas de 1,05, les oscillations de la descente de gradient s’amplifient de part et d’autre de la cible.](assets/readme/descente.png)

À gauche, suivez les segments rouges d'un bord de la parabole à l'autre. À droite, lisez les mêmes déplacements dans l'ordre des itérations. Le pas de 0,2 conduit la courbe bleue vers la cible. Avec 1,05, chaque traversée éloigne un peu plus le point de 3. Le calcul l'explique. Pour cette fonction, le nouvel écart vaut l'ancien multiplié par `1 − 2 × pas`. À 1,05, ce facteur vaut −1,10. Le signe change et l'amplitude augmente.

### Le prix de l'exploration

Dans le problème du bandit, il faut parfois renoncer à l'option qui paraît la meilleure pour essayer une autre action. La probabilité ε règle la fréquence de ces essais. Le regret cumulé mesure ce que coûte la suite des choix par rapport à la meilleure action en moyenne.

![Les regrets finaux pour 0,05 et 0,10 sont presque identiques. Les réglages extrêmes coûtent davantage.](assets/readme/regret.png)

Le point entouré de rouge attire l'œil. Regardez aussi son voisin. Après 200 tirages, les regrets cumulés moyens sur 200 répétitions valent 18,71 et 18,78. Le classement tient à un écart de 0,07. Avant de recommander l'un des réglages, répétez la simulation avec d'autres tirages et comparez la dispersion des résultats à cet écart.

### Un seuil et deux échelles

Une formule 3-SAT impose des contraintes à des variables booléennes. Quand on ajoute des clauses, trouver une affectation qui les satisfait toutes devient de moins en moins probable. Le curseur règle le rapport entre le nombre de clauses et le nombre de variables.

![Sur des formules à dix variables, la proportion satisfaisable passe sous la moitié au rapport 5.](assets/readme/sat.png)

Le trait pointillé repère la valeur de référence 4,26 pour les grandes tailles. La courbe bleue résume des essais sur dix variables, à raison de 400 formules par point. La première proportion inférieure à la moitié apparaît ici à 5. Le générateur tire aussi les variables d'une clause avec remise. Une variable peut donc apparaître plusieurs fois dans la même clause, à la différence du modèle usuel à trois variables distinctes. Cet écart de construction, la taille du problème et le hasard du tirage limitent la comparaison avec le repère asymptotique. Remarquez même la légère remontée au dernier point.

### Retrouver la question dans une autre discipline

| Expérience | Paramètre à faire varier | Observation à comparer |
|---|---|---|
| Classification | Seuil de décision | La précision et le rappel s'égalisent-ils au seuil qui maximise leur moyenne harmonique F1 ? |
| Mise à jour bayésienne | Effectifs de succès et d'échecs | Avec la même proportion de succès, comment change l'intervalle de crédibilité entre 7 sur 10 et 70 sur 100 ? |
| Échantillonnage de Metropolis | Largeur des propositions | Une chaîne qui accepte très souvent ses déplacements visite-t-elle les deux régions de forte probabilité ? |
| Recuit simulé | Température | Dans quelles conditions accepter une hausse momentanée du coût aide-t-il à quitter un minimum local ? |
| Dilemme du prisonnier | Gain de la défection face à un partenaire coopératif | Quand ce gain atteint celui de la coopération mutuelle, que devient l'avantage de coopérer face à un partenaire certain de coopérer ? |

## Installation — Pratique

Utilisez Python avec `numpy`, `matplotlib` et `ipywidgets` 8.x. La première cellule de code importe les widgets sans garde, y compris pour un rendu statique : sans cette bibliothèque, le carnet s'y arrête. [L'environnement d'apprentissage](../../../docker-configurations/notebook-runner/README.md) fournit ces dépendances. Selon les [conditions d'exécution dans le navigateur](../../../docs/reference/pyodide-eligibilite.md), JupyterLite ne sert pas cet atelier : `ipywidgets` est absent de la distribution Pyodide et le carnet figure parmi les refusés.

- **Lire les figures.** La version publiée conserve les graphiques ; GitHub et le site n'exécutent pas les widgets. Les lectures du résultat citent les nombres de leurs figures. Les gardes `check_lecture_anchor.py` et `check_markdown_claims_output.py` contrôlent respectivement l'ancrage des lectures ajoutées sur une sortie réelle et certaines incohérences numériques ; ils ne prouvent pas à eux seuls chaque valeur citée. Avec `BATCH_MODE = True`, les cellules interactives indiquent la valeur par défaut du curseur : c'est un réglage, pas un repli.
- **Agir sur les courbes.** Ouvrez le carnet dans Jupyter avec un noyau actif. Passez `BATCH_MODE` à `False` dans la cellule de paramètres, rejouez-la puis exécutez les cellules de l'expérience choisie dans l'ordre.
- **Reproduire le rendu statique.** Depuis la racine du dépôt, lancez la commande suivante sur une copie de travail.

```bash
python scripts/notebook_tools/notebook_tools.py execute \
  MyIA.AI.Notebooks/cross-series/NotionsInteractives/NotionsInteractives-01-Atelier-Python.ipynb \
  --kernel python3 --batch-mode
```

Pour préparer une copie avec le paramètre interactif depuis le conteneur d'apprentissage, montez la racine du dépôt sous `/work`. Les curseurs deviennent manipulables à l'ouverture dans une session Jupyter active.

```bash
docker run --rm --entrypoint bash -v "$PWD:/work" ghcr.io/jsboige/coursia-learning:latest -lc \
  'python3 -m papermill /work/MyIA.AI.Notebooks/cross-series/NotionsInteractives/NotionsInteractives-01-Atelier-Python.ipynb /work/NotionsInteractives-01-widgets.ipynb --kernel python3 --cwd /work -p BATCH_MODE False'
```

## Pour aller plus loin — Expérimentation

Trois exercices à compléter, sous forme de stubs répartis après les notions 3, 6 et 9, introduisent un élan dans la descente de gradient, estiment une moyenne à partir d'une chaîne de Markov et calculent le seuil de tentation pour d'autres gains. Aucun n'utilise d'erreur volontaire : le carnet s'exécute de bout en bout même sans les compléter. Pour chacun, commencez par choisir ce qui pourrait vous donner tort. Une trajectoire qui oscille suffit-elle à conclure qu'elle diverge ? Une moyenne stable suffit-elle si la chaîne n'a visité qu'un seul des deux modes ?

## Portée

Cet atelier ne remplace pas les séries : il les met côte à côte autour d'un même geste, déplacer un curseur, et d'une même lecture, ce que montre la figure. Chaque notion est approfondie dans sa série d'origine, indiquée dans le tableau et rappelée en fin de carnet.

## Ressources

- [La descente de gradient et ses pas](../../ML/DataScienceWithAgents/02-ML-Cours/MLC-02-Descente-de-gradient-Python.ipynb)
- [Les propositions de Metropolis](../../Probas/Fondations/Probas-02-MCMC-Echantillonnage-Metropolis-Python.ipynb)
- [L'exploration dans les problèmes de bandits](../../ML/ApprentissageParRenforcement/RL-04-Bandits-Manchots-Python.ipynb)
- [Le recuit simulé appliqué au Sudoku](../../Sudoku/Sudoku-04-SimulatedAnnealing-Python.ipynb)
- [Origine des figures et cellules correspondantes](assets/readme/MANIFEST.md)
