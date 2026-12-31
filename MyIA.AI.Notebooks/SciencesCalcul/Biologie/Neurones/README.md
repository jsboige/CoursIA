# Neurones — combien de temps faut-il regarder pour voir une décharge ?

[↑ Biologie](../README.md) · [Dynamiques](../Dynamiques/README.md) · [Évolution](../Evolution/README.md) · [Séquences](../Sequences/README.md) · [Structures](../Structures/README.md)

Le courant est fixé à 0,3. Au bout de 400 millisecondes, le neurone simulé n'a toujours pas franchi le seuil choisi pour détecter une décharge. Faut-il augmenter le courant ? Dans le premier carnet, il suffit de **laisser tourner la même simulation**. Le franchissement arrive à 734,34 millisecondes.

Ce petit retard pose une question que l'on retrouve à chaque changement d'échelle. Qu'est-ce qui relève du système étudié, et qu'est-ce qui tient à la façon dont on le regarde ? À l'échelle d'une population, il faudra connaître l'histoire du stimulus. Sur un signal, il faudra choisir ce que l'on appelle sa complexité. Entre deux régions, il restera à distinguer ce que chacune nous apprend de ce que seule leur réunion permet de savoir.

Les carnets 01 à 04 portent sur des modèles, des signaux simulés et des distributions de probabilités construites pour tester une idée. Vous pouvez donc modifier une hypothèse tout en gardant les autres sous contrôle. Neurones-10 passe à l'enregistrement public de l'activité cérébrale d'un volontaire, sans prétention clinique. Aucune donnée de patient n'intervient dans ces calculs.

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture). Pour commencer sans calcul, suivez les deux couleurs de la [boucle d'hystérésis](#une-population-garde-la-trace-du-stimulus). Pour expérimenter, choisissez un carnet et prédisez le résultat d'un changement avant de l'exécuter. Pour étudier les limites d'une mesure, comparez les deux dernières colonnes du [tableau des signaux](#deux-instruments-pour-une-même-courbe). Neurones-10 se lit après Neurones-03 : il passe aux enregistrements réels et à un modèle de fondation.

## Parcours principal — Licence

| # | Notebook | Ce qu'on y apprend | Public | Pour approfondir |
|---|---|---|---|---|
| 01 | [Le neurone](Neurones-01-Le-Neurone-Python.ipynb) | Choisir ce que l'on conserve d'une impulsion et séparer un seuil de détection d'une perte de stabilité. | Licence, équations différentielles | [Trois modèles](#trois-façons-de-décrire-une-décharge) |
| 02 | [Populations et motifs](Neurones-02-Populations-et-Motifs-Python.ipynb) | Expliquer comment excitation et inhibition entretiennent une activité, une oscillation ou un motif spatial. | Licence avancée, systèmes dynamiques | [Mélanger les connexions](#une-bosse-qui-tient-sans-stimulus) |
| 03 | [Signaux et complexité](Neurones-03-Signaux-et-Complexite-Python.ipynb) · [jumeau Rust](Neurones-03-Signaux-et-Complexite-Rust.ipynb) | Étalonner une mesure sur des courbes familières et repérer le domaine où deux estimations divergent. | Licence avancée, séries temporelles | [Lire les écarts](#deux-instruments-pour-une-même-courbe) · [03b : observer ou intervenir](#observer-un-réseau-ne-suffit-pas) |
| 04 | [Information entre régions](Neurones-04-Information-entre-Regions-Python.ipynb) | Distinguer une information commune, une contribution propre et un renseignement accessible seulement en combinant deux sources. | Master, probabilités discrètes | [Décomposer deux bits](#deux-bits-plusieurs-décompositions) |
| 05 | [Cartes et hasard spatial](Neurones-05-Cartes-et-Hasard-Spatial-Python.ipynb) | Montrer qu'une permutation naïve rejette à tort sur des cartes lisses et que les tests par rotation conservent la lissité. | Licence avancée, statistiques spatiales | — |
| 10 | [Représentations et décodage](Neurones-10-Representations-et-Decodage-Python.ipynb) | Décoder ce qu'une personne regardait à partir d'une seconde d'activité cérébrale et vérifier ce qu'apporte l'entraînement d'un modèle. | Master, signaux et apprentissage | [Décoder un enregistrement réel](#décoder-un-enregistrement-réel) |

Dans chaque carnet, cherchez le modèle, le calcul et le contrôle indépendant. Le *contre-témoin* met ensuite l'explication en difficulté. Si le motif persiste quand on supprime les connexions censées l'entretenir, il faudra trouver une autre explication. La dernière étape consiste à distinguer ce qui est mesuré, en simulation ou sur enregistrement, ce qui est cité et ce qui reste ouvert.

## Approfondissements — Licence avancée

### Trois façons de décrire une décharge

Le modèle de Hodgkin-Huxley donne à voir les phases du potentiel d'action. Avec une stimulation de 10 µA/cm², la tension atteint +40,5 mV, puis redescend jusqu'à −75,1 mV. Lorsque la question porte surtout sur les dates de décharge, un modèle à intégration et fuite (*LIF*) suffit à produire un train de pointes. Dans son essai, le carnet en compte 15 en 100 ms. Pour comparer ces 150 Hz à une autre simulation, il faudrait d'abord accorder le stimulus et la durée de mesure.

Entre ces deux descriptions, le modèle de FitzHugh-Nagumo permet de dessiner une trajectoire dans un plan. La variable rapide `v` et la variable de récupération `w` y évoluent ensemble. À l'intersection des courbes où leurs dérivées s'annulent, on trouve un équilibre. L'étude locale de cet équilibre situe la première perte de stabilité vers `I = 0,29666`, en unités du modèle.

Revenez au balayage du courant. En 400 ms, le détecteur ne voit aucun franchissement de `v = 1` à 0,3 et en voit un à 0,4. L'essai prolongé de l'ouverture explique pourquoi cette fourchette diffère du seuil calculé. Pour reproduire cette comparaison, conservez l'état initial et le critère de détection du balayage.

### Une population garde la trace du stimulus

Dans le modèle de Wilson-Cowan, deux variables résument l'activité moyenne de populations excitatrice et inhibitrice. Pour certains réglages, on trouve trois équilibres dont deux sont stables. Comment savoir lequel le système va rejoindre ?

![À entrée égale, deux niveaux d’activité sont possibles selon le sens du balayage.](assets/readme/hysteresis.png)

Placez mentalement une verticale à `P = −0,2`. En suivant la courbe bleue depuis la gauche, on lit une activité proche de zéro. En revenant par la courbe orange, on lit environ 0,42. La montée a provoqué un saut vers 0,32 et la descente ne ramène le système au repos que vers −0,41. Cette dépendance au trajet suivi s'appelle **hystérésis**. Dans un autre régime du carnet, l'activité oscille et l'on peut étudier comment sa fréquence varie avec l'entrée.

### Une bosse qui tient sans stimulus

En disposant les populations sur une grille, on peut demander à quelle distance deux maxima d'activité apparaîtront l'un de l'autre. L'analyse de la croissance des petites perturbations prédit une longueur d'onde de 13 unités. La transformée de Fourier du motif simulé en donne 14,22. Quand le couplage latéral disparaît, le champ devient uniforme et le pic spectral disparaît avec lui.

Le carnet resserre ensuite la question sur un anneau de 64 neurones. Suffit-il de conserver le nombre de connexions de chaque neurone pour maintenir une zone active au même endroit ?

![Sur un anneau, l’activité reste localisée avec les connexions initiales et se dissipe après leur mélange.](assets/readme/anneau.png)

Dans la carte de gauche, le haut et le bas se rejoignent sur l'anneau. Les deux bandes jaunes appartiennent donc à **une seule bosse**. Après 25 secondes sans entrée, son amplitude vaut 1,248. Sur la carte centrale, les connexions ont été mélangées à degrés conservés. L'amplitude tombe à 0,0119. Le dernier panneau pose une autre question. Une fois l'entrée mobile rétablie, avec quel retard la population suit-elle la direction imposée ?

### Deux instruments pour une même courbe

![Quatre signaux simulés et normalisés, du plus régulier au bruit blanc.](assets/readme/signaux.png)

Le troisième carnet construit quatre signaux de 2 048 points. En remplaçant chaque valeur par un bit selon sa position par rapport à la médiane, on obtient une suite que l'on peut découper en facteurs de Lempel-Ziv. Leur nombre rapporté à la longueur de la suite mesure la nouveauté des motifs rencontrés. Les deux signaux browniens obtiennent ici le même score. Est-ce à dire que leurs tracés sont également rugueux ?

| Signal | Facteurs LZ par point | Dimension de référence | Estimation de Higuchi | Estimation par le spectre |
|---|---:|---:|---:|---:|
| Somme de sinusoïdes | 0,0098 | 1 | 1,006 | 2,230 |
| Synthèse fractionnaire, H = 0,7 | 0,0132 | 1,3 | 1,302 | 1,365 |
| Marche brownienne | 0,0132 | 1,5 | 1,499 | 1,606 |
| Bruit blanc | 0,0972 | 2 | 2,007 | 2,530 |

La méthode de Higuchi examine la longueur apparente de la courbe à plusieurs pas d'observation. Elle distingue ici les deux cas que le comptage des motifs binaires laissait à égalité. L'autre estimation déduit une dimension de la pente du spectre de puissance. La relation utilisée suppose un modèle de mouvement brownien fractionnaire. Étendre cette relation à la courbe lisse ou au bruit blanc produit les plus grands écarts du tableau. Faire la moyenne des deux colonnes masquerait le renseignement le plus utile pour choisir l'instrument.

### Observer un réseau ne suffit pas

Le carnet [Spectre apériodique et criticité](Neurones-03b-Spectre-Aperiodique-et-Criticite-Python.ipynb) (Neurones-03b, licence avancée, séries temporelles) sépare d'abord le fond d'un spectre de ses rythmes avec `fooof`. Il construit ensuite un réseau à seuil dont le rapport de branchement est connu. Pour un rapport de 0,98, en ne captant que 10 % des activations, l'estimation à un seul retard donne 0,696 ; l'ajustement sur plusieurs retards retrouve 0,980. Le contre-témoin est une population sans aucune connexion, qui rend presque les mêmes nombres. Une intervention les sépare : on ajoute des activations et on suit ce qu'elles entraînent. Dans le réseau, chaque unité ajoutée laisse en tout environ 46 activations, elle comprise ; sans connexion, elle ne laisse qu'elle-même. Ces mesures portent sur des populations simulées et ne disent rien du cerveau.

## Approfondissements — Master

### Deux bits, plusieurs décompositions

Prenez deux bits indépendants et équilibrés. On vous dit que la cible vaut 1 si les bits diffèrent et 0 s'ils sont égaux. Connaître le premier laisse les deux réponses aussi probables. Connaître le second seul aussi. Ensemble, ils donnent la réponse avec certitude. La décomposition partielle de l'information (PID) attribue à cette opération de **ou exclusif** un bit de synergie.

Supposez maintenant que les deux sources soient des copies de la cible. Chacune suffit à répondre. On retrouve un bit au total, cette fois redondant. Le carnet ajoute une cible connue d'une seule source et un cas d'indépendance complète. Trois méthodes de décomposition concordent sur ces quatre lois. Un calcul direct de la redondance `I_min` offre un contrôle supplémentaire.

En passant de la loi exacte aux échantillons, même l'indépendance laisse apparaître une petite synergie estimée. Sur vingt tirages de 2 000 observations, la moyenne atteint 0,00047 bit. Ce résultat donne une raison de contrôler l'effet de la taille de l'échantillon avant d'interpréter un très petit signal.

La décomposition intégrée (ΦID) étudie ensuite comment l'information présente dans deux sources se retrouve à l'instant suivant. Dans `copie_de_soi`, chaque source conserve son bit. Deux règles de décomposition, GK et MMI, retrouvent bien deux bits au total. GK les répartit en deux contributions de stockage d'un bit. MMI fait apparaître cinq contributions positives et quatre négatives. Vérifier la somme par [l'information mutuelle décalée](../../../IIT/ICT-Series/ict/signaling_convention.py) ne suffit donc pas à valider l'interprétation de chaque terme.

La section 11 du même carnet définit la **couverture de Markov**, la frontière qui sépare une région interne du reste : une fois ses états connus, l'intérieur n'apprend plus rien sur l'extérieur, soit $I(\mu;\eta\mid b)=0$ (Ramstead et al., 2023). Le carnet mesure cette quantité sur un modèle exact à cinq états. Un lien direct de l'extérieur vers l'intérieur, ajouté en contre-témoin, la rend positive.

Le carnet [Information entre régions — accrétion C# from scratch](Neurones-04b-Information-entre-Regions-From-Scratch-CSharp.ipynb) (Neurones-04b, Master, probabilités discrètes) réécrit en C# les mesures de la bibliothèque `dit`, qui n'existe qu'en Python : la décomposition partielle et la décomposition intégrée y sont réimplémentées avec la seule bibliothèque standard, et le carnet en retrouve les valeurs.

### Décoder un enregistrement réel

Neurones-10 part d'une seconde de magnétoencéphalographie réelle (OpenNeuro ds000117, un participant) et demande si la personne regardait un visage célèbre ou une image brouillée. Une sonde linéaire est testée sur une acquisition entière tenue à l'écart. Le signal brut atteint 0,81. Les jetons d'Universal Brain Model, poids figés, donnent 0,70, comme ceux du même réseau aux poids tirés au hasard. Moyenner tous les jetons efface tout. Le réseau au hasard et les étiquettes mélangées séparent « mieux que le hasard » de « grâce à l'entraînement ».

## Installation — Pratique

Les résultats et les figures se lisent sans installation. Pour refaire les simulations, ouvrez le dossier depuis la racine du dépôt dans un environnement Python 3.11 ou plus récent disposant d'un noyau `python3`.

```bash
python -m pip install jupyterlab ipykernel numpy matplotlib scipy brian2 "dit==2.4" fooof
python -m pip install -e MyIA.AI.Notebooks/IIT/ICT-Series
python -m jupyter lab MyIA.AI.Notebooks/SciencesCalcul/Biologie/Neurones
```

Le premier carnet utilise Brian2, le deuxième les outils d'intégration et de recherche de racines de SciPy. NumPy et Matplotlib suffisent au troisième. Neurones-03b ajoute `fooof`. Neurones-04 importe notamment `PhiID` depuis `dit.pid` et cherche le module local `ict.signaling_convention` en remontant depuis le répertoire courant. Conservez le dossier [ICT-Series](../../../IIT/ICT-Series/) dans l'arborescence. Les sorties de ce carnet indiquent la version 2.4 de `dit`.

Neurones-10 demande d'autres paquets, déclarés en tête du carnet : sous Python 3.13, `python -m pip install universal-brain==0.1.1 neuraltrain==0.5.0 mne pandas scikit-learn ipykernel`. Son premier lancement télécharge environ 2,8 Go.

## Pour aller plus loin — Recherche

Avant de passer à un enregistrement réel, essayez de retrouver la dimension d'un signal dont vous avez fixé les propriétés, puis modifiez sa durée. Dans Neurones-04, appliquez la même démarche à la redondance estimée sur un échantillon. Quel écart accepteriez-vous avant de mettre en cause le modèle ?

La nappe simulée introduit la formation de motifs spatiaux. Les cartes corticales réelles, la dynamique issue d'un connectome et la criticité demandent des données et des contrôles supplémentaires. Neurones-03b montre pourquoi observer ne suffit pas à dire qu'un réseau est critique. Les applications aux enregistrements cérébraux citées dans Neurones-04 situent ces questions dans la littérature.

## Ressources

- [Comparer Higuchi et Lempel-Ziv](../../../IIT/ICT-Series/lentilles/ICT-36c-FLens-HiguchiBridge-Python.ipynb) et [étudier la composante apériodique du spectre](../../../IIT/ICT-Series/lentilles/ICT-36f-FLens-SpecParam-Python.ipynb) prolongent le travail sur les signaux.
- [Conventions de signalisation](../../../IIT/ICT-Series/ICT-26-SignalingConvention-Python.ipynb) présente l'information mutuelle utilisée pour le contrôle de Neurones-04.
- [ICT-04c](../../../IIT/ICT-Series/ICT-04c-ScaleFreeSignatures-Python.ipynb) teste une loi de puissance sur les avalanches d'un arbre de branchement abstrait. Neurones-03b y ajoute un réseau dont chaque connexion est connue, que l'on peut observer en partie puis perturber.
- Le [manifeste des figures](assets/readme/MANIFEST.md) identifie les sorties des simulations et décrit les graphiques.
