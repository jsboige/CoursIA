# ICT-08 — ce qui attire un animat, ce qu’il prévoit et ce qu’il peut faire

[↑ Série ICT](../README.md) · [Trajectoires et régimes](../README.md#strate-3--trajectoires-intégrées-régime-dépendance) · [Tous les parcours](../../../README.md)

Sur une grille, une cible se déplace. Un poursuivant fonce vers elle, un autre vise l’endroit où il pense la rejoindre. Le second dispose d’un modèle du mouvement. Quand la cible change brusquement de direction, il peut **mieux prévoir sa position et la rattraper moins souvent**. Comment juger alors de l’utilité de ce modèle ?

Un *animat* est ici un agent simulé dont on peut observer les déplacements et modifier les règles de décision. La *valence* donne à une source son pouvoir d’attraction ou de répulsion pour cet agent. En séparant ce qui attire l’animat, ce qu’il sait prévoir et les effets qu’il peut produire, on découvre pourquoi une même trajectoire peut se prêter à plusieurs explications. Une connaissance élémentaire de Python et des moyennes suffit pour commencer. Les expériences ne supposent aucune formation préalable aux théories de la conscience.

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture). Le point de départ dépend de ce que vous voulez observer.

- **Découvrir** · Lisez la [question du palier 08](#parcours-principal--licence), puis regardez les deux poursuivants de [08a](#08a--viser-la-source-ou-la-devancer).
- **Approfondir** · Suivez un signal qui devient attirant en 08b, modifie une trajectoire en 08c et rencontre les limites de l’action en 08d.
- **Explorer** · Demandez-vous [ce qu’une observation vaut avant de l’acheter](#08e--le-prix-de-la-mesure) et comparez deux méthodes de calcul.

## Parcours principal — Licence

| # | Notebook | Ce qu'on y apprend | Public | Pour approfondir |
|---|---|---|---|---|
| 08 | [Dissociation entre saillance et prégnance](../ICT-Dissociation-SaillancePregnance-Python.ipynb) | Distinguer ce qui rend un signal détectable de ce qui pousse l’agent à s’en approcher une fois qu’il l’a détecté. | Licence | [08a](ICT-08a-ValenceFieldsAndAnimats-Python.ipynb) · [08b](ICT-08b-LearnedValence-Python.ipynb) · [08c](ICT-08c-PregnanceAnimat-Python.ipynb) · [08d](ICT-08d-InhibitedActionAnimat-Python.ipynb) · [08e](ICT-08e-Value-of-Information-Animat-Python.ipynb) |

Le carnet de synthèse se trouve dans la série ICT. Il propose de compter d’abord toutes les approches, puis de rapporter les approches aux seules occasions où le signal a été détecté. Un objet très visible, donc saillant, a davantage d’occasions de déclencher une approche. Une fois la détection acquise, qu’est-ce qui emporte la décision ? Dans le modèle de synthèse, la séparation attendue entre visibilité et attrait échoue quand on mesure l’engagement total. Elle se vérifie pour la décision conditionnelle à la détection. Les expériences de ce dossier permettent d’isoler, une à une, les grandeurs qui interviennent dans la réponse.

## Approfondissements — Licence avancée

### 08a — Viser la source ou la devancer

Dans [Champs de valence et animats](ICT-08a-ValenceFieldsAndAnimats-Python.ipynb), une source attire et les obstacles repoussent. Le poursuivant réactif suit la pente locale de ce champ. L’autre estime la position de la source quatre pas à l’avance. Sur une cible lente et rectiligne, les deux réussissent si bien que le taux de capture ne permet guère de les distinguer. Accélérer la source rend la différence visible.

![Sur une trajectoire rectiligne de la source, la poursuite directe en bleu et l’interception en rouge se superposent en grande partie.](assets/readme/poursuite.png)

Le carnet mène deux expériences distinctes. Dans l’une, la capture mesure la fraction des pas où l’agent se trouve à portée de la source rapide. Dans l’autre, on compare l’erreur quadratique de prévision à celle de la *persistance*, qui prend la position actuelle pour prévision de la position future. Le tableau rapproche les résultats par type de mouvement. Les taux de capture sont des moyennes sur cinq essais après exclusion des cent premiers pas. Les erreurs sont calculées sur une autre trajectoire par régime, avec les paramètres par défaut du générateur.

| Mouvement | Capture du réactif | Capture de l’anticipateur | Erreur de la persistance | Erreur du prédicteur |
|---|---:|---:|---:|---:|
| Rectiligne, dit balistique | 0,018 | 0,072 | 14,95 | 2,44 |
| Erratique | 0,350 | 0,332 | 11,21 | 5,44 |

Sur la seconde ligne, le prédicteur fait mieux que la persistance, la moyenne mobile et le modèle autorégressif testé. Pourtant, sur la cible rapide, l’anticipateur passe un peu moins de temps à portée que le réactif. Avant d’attribuer cet écart à la qualité de la prévision, il faudrait mesurer les deux critères sur les mêmes trajectoires et faire varier l’avance prise par le poursuivant.

### 08b — Apprendre ce qui attire

[Valence apprise en Python](ICT-08b-LearnedValence-Python.ipynb) et son [jumeau C#](ICT-08b-LearnedValence-CSharp.ipynb) retirent la grille pour se concentrer sur l’association. Un signal initialement neutre accompagne une source attractive. À chaque présentation, la règle réduit d’une fraction fixe l’écart entre la valence du signal et celle de la source. Après cinquante présentations, le gain atteint 0,9948. Le signal témoin, jamais associé, reste à zéro.

Que se passe-t-il si le signal continue de paraître seul ? La même règle ramène progressivement la valeur acquise vers zéro. La figure suit une séquence plus longue, avec soixante présentations avant le retrait de la source.

![La valence du signal monte près de un en présence de la source, puis redescend vers zéro quand le signal est présenté seul.](assets/readme/extinction.png)

L’agent pourrait-il avoir simplement appris à mieux prédire ? Le carnet maintient d’abord le prédicteur inchangé pendant que la valence évolue. Il construit ensuite un témoin où les deux varient ensemble. Le critère de séparation échoue dans ce second montage. Ce contrôle montre que la mesure sait distinguer les deux situations construites.

### 08c — Passer de la valeur au mouvement

Dans [Prégnance et comportement](ICT-08c-PregnanceAnimat-Python.ipynb), l’animat se déplace et choisit. Une valeur acquise se traduit-elle par une tendance à s’engager dans une action ? Avec la graine 0, la fréquence d’approche du signal conditionné atteint 0,625 contre 0,1125 pour le témoin. Après extinction, la fréquence d’approche baisse à son tour.

Pour comparer les régimes sur cinq graines, divisez l’erreur du prédicteur par celle de la persistance. Le point de repère est désormais **1**. Le rapport moyen passe de 0,197 en mouvement balistique à 0,816 en mouvement erratique. L’avantage se réduit, mais subsiste. Il s’inverse en régime bruité, où le rapport atteint 2,702. Pendant ce temps, le transfert de valence, l’engagement et la réversibilité satisfont les critères du carnet sur les cinq graines. La capacité à prévoir le mouvement peut donc se dégrader sans entraîner la disparition du comportement appris dans cette simulation.

### 08d — Vouloir agir et pouvoir agir

[Action inhibée](ICT-08d-InhibitedActionAnimat-Python.ipynb) installe le même type de décision sur un anneau de neuf positions. La consigne est de rejoindre la position zéro. Le paramètre $α$ règle la prise de l’action choisie sur le déplacement effectif.

![Avec contrôle, la trajectoire rejoint zéro et y reste. Sous inhibition, elle s’en éloigne à plusieurs reprises.](assets/readme/controle.png)

À gauche, l’agent atteint la cible et y reste. Sa trajectoire couvre trois positions. À droite, sous inhibition, elle en visite huit. Les deux dessins utilisent des graines différentes. Ils illustrent le risque de confondre variété des états visités et maîtrise du déplacement. Un essai distinct, sur 800 pas, mesure le temps passé dans la zone cible, qui comprend zéro et ses deux voisins. La fraction observée tombe de 1 sous contrôle à 0,294 sous inhibition.

Le carnet étudie aussi la diversité des **actions choisies**. Leur entropie passe de 1,097 à 0,268 dans l’essai présenté. Un agent peut ainsi répéter ses choix alors même que ses déplacements deviennent plus dispersés. Le calcul déterministe de [dette d’irréversibilité](../ICT-18-ArrowOfTimeReversibilization-Python.ipynb) affine encore le diagnostic du modèle. Sous inhibition, inverser l’action laisse cette dette inchangée, tandis qu’à contrôle partiel l’écart atteint trois unités. L’expérience porte sur les transitions de l’anneau et ne permet aucune conclusion clinique.

### 08e — Le prix de la mesure

Le [carnet Python](ICT-08e-Value-of-Information-Animat-Python.ipynb) et sa [version C#](ICT-08e-Value-of-Information-Animat-CSharp.ipynb) isolent une décision antérieure au mouvement. Une observation mérite son coût si ce qu’elle apprend permet d’améliorer suffisamment le choix. Les exemples du forage et du parapluie fournissent des problèmes de décision autonomes où l’on peut faire les comptes.

Pour le forage, connaître parfaitement l’état du terrain améliorerait l’utilité espérée de 390 000 unités. C’est la valeur de l’information parfaite, ou EVPI. Le relevé sismique imparfait apporte 253 000 unités en moyenne, sa valeur d’information échantillonnale ou EVSI. Après un coût de 60 000, il reste **193 000 unités de gain espéré**. Au coût de 253 000, le gain net est nul et la convention du carnet réserve l’observation aux gains strictement positifs.

Le parapluie donne une autre échelle. Le signal étudié vaut 0,375 pour une information parfaite de 3,5, soit environ 10,7 % de sa valeur. Comparez les deux témoins. Un signal indépendant de l’état ne vaut rien, tandis qu’un observateur infaillible retrouve la valeur de l’information parfaite.

[Provenance des figures](assets/readme/MANIFEST.md)

## Installation — tous niveaux

Depuis la racine du dépôt, dans un environnement Python 3.9 ou ultérieur compatible avec les dépendances choisies, installez le [paquet de la série](../pyproject.toml). Cette installation rend `ict` accessible même si le noyau démarre dans le sous-dossier.

```bash
python -m pip install -e MyIA.AI.Notebooks/IIT/ICT-Series
python -m pip install jupyterlab ipykernel
jupyter lab MyIA.AI.Notebooks/IIT/ICT-Series/ICT-08-ValenceFieldsAndAnimats
```

Le calcul local emploie NumPy, SciPy, Matplotlib et, en 08d, pandas. Il fonctionne sur processeur sans PyPhi. Pour les jumeaux, sélectionnez le noyau C# de .NET Interactive. Le 08b programme lui-même la règle d’apprentissage. Le 08e charge [VoiBcl.cs](../VoiBcl.cs) depuis le dossier parent.

La comparaison des moteurs en 08e comporte deux étapes. La première lit le [rapport enregistré](../../../Probas/DecisionTheory/voi/comparison.json), accessible aussi au carnet C#. La seconde, dans le carnet Python, lance le [comparateur](../../../Probas/DecisionTheory/voi/run_comparison.py) et nécessite .NET ainsi que l’environnement PyMC. Pour étudier seulement les calculs directs et le rapport, sautez cette cellule de relance. Les résultats des deux moteurs sont jugés selon les tolérances du rapport.

## Pour aller plus loin — Recherche

Reprenez la [matrice des dissociations](../../../../docs/ict/dissociations-matrix.md) et choisissez deux mesures qui semblaient devoir évoluer ensemble. Pourriez-vous obtenir davantage de détections sans augmenter la probabilité d’approche une fois la source vue ? Pour prolonger 08e vers 08d, imaginez un capteur payant sur l’anneau. Quand l’action perd toute influence sur le prochain état, dans quelles conditions une observation plus précise changerait-elle encore le choix optimal ? Cette expérience reste à construire.

[DecInfer-05](../../../Probas/DecisionTheory/DecInfer/DecInfer-05-Value-Information-CSharp.ipynb), [DecPyMC-05](../../../Probas/DecisionTheory/DecPyMC/DecPyMC-05-Value-Information-Python.ipynb) et [Actuariat-05](../../../Probas/DecisionTheory/Actuariat/Actuariat-05-Valeur-Info-Souscription-Python.ipynb) reprennent la valeur de l’information avec d’autres outils ou d’autres décisions. La [suite du parcours ICT](../ICT-09-AxelrodStrategicMorphodynamics-Python.ipynb) fait dépendre la trajectoire des décisions d’autres agents.

## Ressources — tous niveaux

- Le [cadrage ICT](../ICT-0-Framing.md) et la [série complète](../README.md) situent les expériences parmi les modèles de trajectoires.
- Pour refaire les mesures, ouvrez le code du [champ de valence](../ict/valence.py), de [l’apprentissage](../ict/learned_valence.py), de [l’animat mobile](../ict/pregnance_animat.py), de [l’action inhibée](../ict/inhibited_action.py) et de [la décision sous incertitude](../ict/voi.py).
