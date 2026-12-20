---
pagetitle: "PhysiqueML — apprendre avec les lois physiques"
---

# PhysiqueML · Apprendre avec les lois physiques

[↑ Physique](../README.md) · [Calcul numérique](../Numerique/README.md) · [Origine des exemples](#provenance-et-licences)

Un pendule oscille devant un capteur qui ne mesure que la position horizontale de la masse. À gauche du graphique, le trait noir donne l’angle réel. Le filtre, en orange, estime cet angle à partir des mesures. Sa bande d’incertitude est étroite. Elle reste pourtant loin du trait noir.

![À gauche, le filtre suit une trajectoire qui reste loin de la vérité. À droite, sous un bruit élevé, l’erreur sort de la bande prévue.](assets/readme/pendule.png)

Le capteur mesure le sinus de l’angle. Au premier instant, $\theta$ et $\pi-\theta$ donnent donc la même lecture. Si l’on place le pendule du mauvais côté au départ, la suite des mesures suffira-t-elle à corriger cette erreur ? Le [carnet 10](PhysiqueML-10-Kalman-EKF-Python.ipynb) vous permet de refaire l’expérience.

Cette question se pose chaque fois que l’on combine des observations avec une loi physique. Parfois on connaît le mouvement et on cherche l’état du système. Parfois on observe une trajectoire et on cherche un coefficient de l’équation. On peut aussi connaître l’équation entière et vouloir en calculer la solution. Ces trois problèmes demandent des contrôles différents. Vous apprendrez à choisir une grandeur que le modèle n’a pas utilisée pour s’ajuster, puis à mesurer ce qu’il a réellement retrouvé.

Pour commencer, il suffit de savoir manipuler un tableau en Python, multiplier des matrices et dériver une fonction. Le premier carnet reprend les outils de calcul utiles à la suite. Les expériences utilisent des données simulées, ce qui donne au lecteur la possibilité de comparer l’estimation à la valeur cachée.

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture).

- **Découverte** — Parcourez la table, puis retrouvez [le pendule](#le-pendule-vu-de-côté) et découvrez [comment estimer une variable sans capteur](#une-variable-sur-deux).
- **Licence** — Après 00, suivez 06, 07 et 13 pour résoudre une équation et en identifier les coefficients, ou 10 puis 11 pour corriger une prévision à chaque nouvelle mesure.
- **Recherche** — Examinez [le choix du témoin](#une-comparaison-à-construire) et la [carte des méthodes](#carte-des-méthodes). Pour chaque résultat, repérez ce qui est connu du modèle, ce qui lui est fourni et ce qui reste à vérifier.

## Parcours principal — Licence

| # | Notebook | Ce qu'on y apprend | Public | Pour approfondir |
|---|---|---|---|---|
| 00 | [Révision mathématique](PhysiqueML-00-Revue-Mathematique-Python.ipynb) | Repérer une erreur de discrétisation et vérifier une dérivée par deux calculs indépendants. | Licence | [Énergie](#un-oscillateur-qui-gagne-de-lénergie) |
| 06 | [Résoudre une équation avec un réseau](PhysiqueML-06-PINN-Forward-Python.ipynb) | Comparer la solution apprise à une solution de référence et à un calcul par volumes finis. | Licence avancée | [Problème direct](#une-loi-dans-la-fonction-de-perte) |
| 07 | [Identifier les coefficients de Burgers](PhysiqueML-07-PINN-Inverse-Python.ipynb) | Distinguer une trajectoire bien ajustée d’une viscosité correctement estimée. | Licence avancée | [Problème inverse](#deux-coefficients-une-même-trajectoire) |
| 10 | [Du filtre de Kalman au pendule](PhysiqueML-10-Kalman-EKF-Python.ipynb) | Estimer une vitesse cachée et contrôler la fréquence à laquelle l’intervalle annoncé contient la vérité. | Licence | [Ambiguïté](#le-pendule-vu-de-côté) |
| 11 | [Assimiler des observations dans Lorenz-96](PhysiqueML-11-EnKF-Lorenz96-Python.ipynb) | Corriger les variables non observées et reconnaître une erreur du modèle dynamique. | Licence avancée | [Ensemble](#une-variable-sur-deux) · [Forçage](#quand-le-modèle-se-trompe) |
| 13 | [Écrire le problème avec DeepXDE](PhysiqueML-13-DeepXDE-Python.ipynb) | Imposer des conditions aux limites, estimer une diffusivité et choisir de nouveaux points de calcul. | Licence avancée | [Contraintes](#ce-que-la-formule-garantit) |

Les numéros reprennent ceux de la [collection d’origine](https://github.com/ktgster/physics-informed-ml). La table ci-dessus donne les expériences disponibles ici. La carte en fin de page permet de situer les autres méthodes dans le cours.

## Approfondissements — Licence avancée

### Un oscillateur qui gagne de l’énergie

Le carnet 00 part d’un oscillateur sans frottement. Son énergie devrait rester constante. Après 200 pas de 0,05, l’écart absolu à l’énergie initiale atteint 12,632 avec la méthode d’Euler explicite et environ $5{,}55 \times 10^{-6}$ avec la méthode de Runge–Kutta d’ordre quatre. La physique est restée la même. La différence vient de la façon d’avancer dans le temps.

Pour comprendre la dérive, écrivez un pas d’Euler pour la position et la vitesse. Avec la pulsation $\omega$ et le pas $h$, l’énergie est multipliée à chaque pas par $1+\omega^2 h^2$. Ici, cela donne 1,01. Reprenez ce facteur deux cents fois en partant de l’énergie initiale 2. Vous pouvez prédire le résultat du programme avant de le lancer.

Les autres calculs préparent deux manières de contrôler un modèle. Commencez par approcher la dérivée du sinus avec une différence centrée. Quand le pas est divisé par deux, l’erreur décroît ici à peu près d’un facteur quatre. Dans un autre essai, la différence centrée et la dérivation automatique de PyTorch sont toutes deux confrontées au gradient calculé à la main. Pour les filtres, le conditionnement d’une loi gaussienne montre comment observer une composante modifie l’estimation d’une autre. Essayez de mettre à zéro la covariance qui les relie. La décomposition en valeurs singulières, les moindres carrés et la transformée de Fourier complètent cette préparation.

### Une loi dans la fonction de perte

En 06, un réseau de neurones informé par la physique (*physics-informed neural network*, PINN) reçoit un instant et prédit le déplacement d’un oscillateur, cette fois amorti. On dérive sa sortie pour la substituer dans l’équation. Si le déplacement proposé satisfaisait la loi exactement, le résidu de cette substitution serait nul. Le réseau ajuste ses paramètres pour réduire ce résidu et respecter les conditions initiales. Sur une grille de contrôle indépendante, son erreur relative en norme $L^2$ atteint pourtant 1,099 après 301 itérations. Sur cette grille, la norme de l’erreur dépasse donc celle du déplacement à prédire.

Avec l’équation de Burgers visqueuse, on dispose d’un autre moyen de vérifier le calcul. Le champ $u$ dépend de la position $x$ et du temps $t$. Son évolution combine transport et diffusion.

$u_t + u\,u_x = \nu\,u_{xx}$

Le profil initial est $-\sin(\pi x)$ sur un domaine périodique et la viscosité vaut $\nu=0{,}01/\pi$. Le carnet construit une référence par la transformation de Cole–Hopf. À l’instant 0,5, il l’interpole sur les points d’évaluation de chaque méthode. La racine de l’erreur quadratique moyenne (RMSE) exprime alors l’écart dans les unités du champ.

| Calcul de 06 | Évaluation | RMSE | Durée enregistrée |
|---|---|---:|---:|
| Volumes finis, flux de Rusanov, diffusion centrée et intégration implicite BDF | 512 centres de cellules | 0,01285 | 2,10 s |
| PINN après 3 000 mises à jour | 256 positions | 0,1573 | 10,70 s |

Le réseau donne ici une erreur 12,24 fois plus élevée. Les grilles, les budgets de calcul et la nature des durées diffèrent. On mesure le temps d’intégration du solveur et le temps d’entraînement du réseau. Pour tester plusieurs instants une fois le réseau ajusté, quelle durée faudrait-il encore mesurer ?

### Deux coefficients, une même trajectoire

Le 07 retourne le problème. On observe des valeurs du champ et on demande au réseau de retrouver les deux coefficients dans $u_t+\lambda_1 u\,u_x=\lambda_2 u_{xx}$. La simulation qui fournit les observations a utilisé 1 pour le transport et environ 0,003183 pour la viscosité. Le carnet prélève les observations sur une grille de 25 instants et 128 positions.

| Observations | Bruit | Transport estimé | Viscosité estimée | Perte finale |
|---:|---:|---:|---:|---:|
| 1 024 | 0 % | 0,98398 | 0,014787 | 0,3537 |
| 1 024 | 1 % | 0,97891 | 0,016193 | 0,3568 |
| 512 | 1 % | 0,94780 | 0,018174 | 0,3180 |

Regardez la dernière ligne. Elle donne la plus petite perte du tableau et l’estimation de viscosité la plus éloignée de la cible. Même sans bruit, la viscosité estimée dépasse quatre fois sa vraie valeur. La perte additionne des erreurs de données, de résidu et de conditions initiales et aux limites, avec des poids différents. Elle n’évalue jamais directement l’erreur sur les coefficients. Les graines changent aussi d’une ligne à l’autre. Pour isoler l’effet du bruit, reprenez les mêmes observations et les mêmes initialisations avant de les perturber.

### Le pendule vu de côté

Le 10 commence par un mobile dont on mesure seulement la position. Le filtre de Kalman prédit où se trouvera le mobile, puis utilise l’écart entre cette prévision et la mesure pour corriger à la fois position et vitesse. La RMSE de position passe de 1,95 pour les mesures brutes à 0,80 après filtrage. La vitesse, jamais mesurée, est estimée avec une RMSE de 0,97. Lors d’une coupure du GPS dans le modèle à deux dimensions, la RMSE par coordonnée atteint 2,39, contre 0,50 hors coupure.

Pour le pendule, le filtre de Kalman étendu (EKF) remplace localement les équations non linéaires par leur approximation linéaire autour de la trajectoire estimée. À quel endroit faut-il prendre cette approximation ? C’est ce que montre la figure d’ouverture. La simulation commence à 0,4 radian. Le filtre de gauche part de $\pi-0{,}4$, avec une variance initiale de 0,01. Après les cinquante premiers pas, sa RMSE angulaire atteint 3,229 radians. La bande à deux écarts-types ne contient **jamais** l’angle réel sur la période évaluée. Quand le filtre part près de la bonne solution, la RMSE tombe à 0,053 et la couverture atteint 96 %.

En augmentant la variance initiale jusqu’à 100 sur la mauvaise branche, la couverture reste nulle. L’exercice propose de changer ce que l’on observe. Si le capteur donne aussi la coordonnée verticale, quelle différence verra-t-il dès le premier instant entre les deux positions que le sinus confondait ?

### Une variable sur deux

Le 11 place quarante variables sur un anneau régi par les équations de Lorenz-96. Une première simulation tient lieu de réalité. On en prélève une variable sur deux, en ajoutant du bruit. Le filtre de Kalman d’ensemble (EnKF) fait évoluer plusieurs états possibles en parallèle. Si, d’un membre à l’autre, une variable cachée varie de concert avec sa voisine mesurée, l’observation de cette voisine permet de la corriger.

![Le filtre d’ensemble suit la variable mesurée en bleu et reconstitue sa voisine non mesurée en orange.](assets/readme/assimilation.png)

Sur la seconde moitié des 1 000 cycles, la moyenne des RMSE par cycle vaut 5,38 en prévision libre. Avec vingt membres, une inflation de 1,05 et une localisation de rayon 4, elle tombe à 0,403. Séparez maintenant les variables. On obtient 0,367 pour celles qui disposent d’un capteur et 0,430 pour les autres. Le panneau de droite montre où subsiste l’écart sur une variable cachée. Les deux tracés couvrent les cycles 400 à 599, renumérotés à partir de zéro.

Avec peu de membres, deux variables éloignées peuvent sembler liées par le hasard des tirages. La localisation atténue les covariances selon la distance sur l’anneau. Dans le balayage séparé des tailles d’ensemble, qui utilise une autre graine, les erreurs avec localisation sont de 0,454, 0,409 et 0,392 pour 10, 20 et 40 membres. Sans localisation, la RMSE est de l’ordre de 4 à 5. Les valeurs précises sont sensibles à l’environnement numérique. Comparez-les à la dispersion annoncée par l’ensemble. Une faible dispersion peut ici accompagner une très mauvaise prévision.

### Quand le modèle se trompe

Jusqu’ici, la simulation et le filtre partageaient le même forçage, $F=8$. Donnez maintenant au filtre la valeur 6. L’erreur de l’EnKF passe à 1,062. En élargissant la dispersion des membres avec une inflation de 1,2, on obtient 0,877. Une autre idée consiste à inclure le forçage parmi les inconnues de l’état. Le filtre termine alors à 8,10 pour le forçage et l’erreur moyenne sur la seconde moitié descend à 0,406.

![À gauche, erreurs des filtres avec la dynamique exacte. À droite, le forçage incorrect produit un pic d’erreur que réduit l’estimation de ce paramètre.](assets/readme/localisation.png)

Le graphique permet de revenir à l’EKF de 10. Quand le modèle est exact, l’EKF avec un bruit de processus réglé à 0,001 obtient 0,316, mieux que les 0,403 de l’ensemble de référence. À droite, avec le forçage erroné et le réglage 0,01, la pointe bleue atteint 3,78 au pas 199. Une moyenne sur la fin du parcours aurait entièrement masqué cet épisode.

### Ce que la formule garantit

Le 13 reprend les problèmes direct et inverse dans DeepXDE. Pour l’équation de la chaleur, le premier réseau donne une RMSE de 0,003945 sur 101 points à l’instant 0,5. Pour imposer le profil initial et les bords, le carnet transforme ensuite la sortie libre $v$ du réseau en

$u(x,t)=\sin(\pi x)+t\,x(1-x)\,v(x,t)$.

À l’instant zéro et aux extrémités du domaine, le second terme s’annule quels que soient les poids appris. L’écart maximal au profil initial reste sous $3\times 10^{-7}$. Pour juger la solution à l’intérieur du domaine, il faut encore y tester l’équation. Dans le problème inverse suivant, cinq capteurs synthétiques conduisent à une diffusivité estimée de 0,3378 pour une valeur vraie de 0,4.

Enfin, le carnet revient à Burgers avec des valeurs nulles imposées aux bords. Il ajoute au calcul les trente points où le résidu est le plus fort parmi 1 500 candidats. Après 500 itérations supplémentaires, le maximum sur ces mêmes candidats **augmente** de 0,7818 à 1,145. Les points ont servi à la fois au choix et à la mesure. L’exercice propose de comparer ce raffinement à un ajout uniforme. Réservez une troisième grille pour départager les deux stratégies.

## Installation — tous niveaux

Ouvrez les carnets avec un noyau Python 3 dans un environnement isolé. Pour le parcours 00, 06, 07 et 13, installez les bibliothèques de calcul et choisissez la version de PyTorch adaptée à votre machine.

```bash
python -m pip install numpy scipy torch deepxde
```

Pour 10 et 11, installez les outils de simulation, de visualisation et d’inférence. Les cellules de comparaison probabiliste utilisent PyMC et peuvent prendre davantage de temps que les filtres.

```bash
python -m pip install numpy matplotlib pymc pytensor arviz
```

Les sorties de 06 et 07 indiquent un calcul sur CPU avec PyTorch 2.11.0. Dans 13, démarrez un noyau neuf pour que la première cellule sélectionne le moteur PyTorch avant d’importer DeepXDE. La version utilisée y est 1.15.1. Les carnets de filtrage indiquent NumPy 2.4.2, PyMC 5.28.5 et ArviZ 0.23.4. Relevez les versions et les graines de votre essai, en particulier quand vous comparez des trajectoires chaotiques. Exécutez les cellules dans l’ordre. Les exercices signalés comme tels proposent des fonctions à compléter.

## Pour aller plus loin — Recherche

### Une comparaison à construire

Comment vérifier que les mesures suffisent à identifier un paramètre ? Reprenez 07. Fixez la grille et répétez l’apprentissage à partir de plusieurs valeurs initiales de la viscosité. Pour chaque essai, gardez la perte finale, l’erreur sur une grille indépendante et l’écart à la viscosité connue. Si deux réglages produisent des champs très proches avec des viscosités éloignées, cherchez les régions où leurs dérivées secondes diffèrent le plus. C’est là que la diffusion intervient dans l’équation. Que gagnerait-on à y placer de nouveaux capteurs ?

En 11, le contrôle par échantillonnage bayésien pose un autre problème. Pour comparer le filtre et l’échantillonneur NUTS, le carnet réduit le système à huit variables et la fenêtre à six pas. Leurs erreurs sur cette expérience courte se lisent ensemble. Les reporter dans le tableau du système à quarante variables changerait le sens de la comparaison.

### Carte des méthodes

Cette carte suit la numérotation des exemples de la source. La colonne de droite indique où travailler une notion dans CoursIA. Une ligne peut conduire à un prérequis, à une question voisine ou au carnet qui réalise l’expérience.

| Repère | Question ou méthode de la source | Point d’appui dans le cours |
|---|---|---|
| 00 | Algèbre linéaire, équations différentielles, dérivation et FFT | [Révision mathématique](PhysiqueML-00-Revue-Mathematique-Python.ipynb) et [analyse fréquentielle](../../Informatique/SignalProcessing/SignalProcessing-01-Le-Signal-Dans-Le-Domaine-Frequentiel-Python.ipynb) |
| 01 | Résoudre un oscillateur, le système de Van der Pol ou l’équation de la chaleur | [Volumes finis](../Numerique/Numerique-01-Burgers-Volumes-Finis-Python.ipynb) et [schémas d’ordre deux](../Numerique/Numerique-01b-Schemas-Ordre-Deux-MUSCL-Richtmyer-Python.ipynb) pour comparer les discrétisations |
| 02 | Extraire les modes d’un sillage de von Kármán ou d’un oscillateur par POD, DMD et matrices de Hankel | [Dynamiques de populations](../../Biologie/Dynamiques/Dynamiques-01-Populations-et-Epidemies-Python.ipynb) pour étudier une trajectoire connue |
| 03 | Identifier par régression parcimonieuse les équations de Lorenz ou du pendule avec SINDy | Comparer au [pendule de 10](PhysiqueML-10-Kalman-EKF-Python.ipynb), dont la forme de l’équation est donnée |
| 04 | Apprendre le champ de vitesses d’une spirale par une équation différentielle neuronale | Reprendre l’intégration temporelle de [00](PhysiqueML-00-Revue-Mathematique-Python.ipynb) |
| 05 | Compléter un modèle hybride de Lotka–Volterra dont des interactions sont inconnues | Partir du [modèle de population](../../Biologie/Dynamiques/Dynamiques-01-Populations-et-Epidemies-Python.ipynb) avant de choisir la partie à apprendre |
| 06 | PINN direct pour un oscillateur et pour Burgers | [Solution apprise et calcul classique](PhysiqueML-06-PINN-Forward-Python.ipynb) |
| 07 | PINN inverse pour Burgers | [Estimation du transport et de la viscosité](PhysiqueML-07-PINN-Inverse-Python.ipynb) |
| 08 | Apprendre un opérateur de primitive ou de résolution de Burgers avec FNO et DeepONet | [Représentations de Fourier](../../../ML/DataScienceWithAgents/03-Deep-Learning/3.4d-Fourier-Features-Biais-Spectral-Python.ipynb) pour étudier le biais spectral |
| 09 | Processus gaussiens et optimisation bayésienne sur les fonctions de Forrester et de Branin | Reprendre le conditionnement gaussien de [00](PhysiqueML-00-Revue-Mathematique-Python.ipynb) |
| 10 | Suivi à vitesse constante et pendule observé par le sinus de l’angle | [Kalman et EKF](PhysiqueML-10-Kalman-EKF-Python.ipynb) |
| 11 | Assimiler des observations partielles dans Lorenz-96 | [Filtre d’ensemble](PhysiqueML-11-EnKF-Lorenz96-Python.ipynb) |
| 12 | PySINDy, dynamique forcée de Lotka–Volterra, contraintes et découverte de l’équation de Burgers par PDE-FIND | Comparer la recherche de la loi à l’[identification de coefficients](PhysiqueML-07-PINN-Inverse-Python.ipynb) dans une loi donnée |
| 13 | Équation de la chaleur, diffusion inverse et raffinement pour Burgers | [DeepXDE](PhysiqueML-13-DeepXDE-Python.ipynb) |
| 14 | Apprendre un opérateur pour l’écoulement de Darcy avec PhysicsNeMo | Étudier d’abord le rôle du résidu physique en [06](PhysiqueML-06-PINN-Forward-Python.ipynb) |
| 15 | Diffusion sur maillage par réseau de graphes et MeshGraphNet | Comparer le voisinage des nœuds au partage de flux entre cellules en [volumes finis](../Numerique/Numerique-01-Burgers-Volumes-Finis-Python.ipynb) |
| 16 | Spirale avec `torchdiffeq`, optimisation de Hartmann-6 et de Branin sous contraintes avec BoTorch, suivi radar avec FilterPy | Pour le volet radar, confronter le filtre de Kalman à points sigma (UKF) à la linéarisation de [10](PhysiqueML-10-Kalman-EKF-Python.ipynb) |
| 17 | Retrouver la troisième loi de Kepler ou la gravitation de Newton par régression symbolique | [Découverte d’équations](../../../ML/ApprentissageSymbolique/SL-14-AIFeynman-Discover-Equations-Python.ipynb) |
| 18 | Symétries des amas de Lennard-Jones et réseau hamiltonien pour le pendule | [Théorème de Noether](../Jauge/Jauge-01-Theoreme-Noether-Python.ipynb) et dérive d’énergie de [00](PhysiqueML-00-Revue-Mathematique-Python.ipynb) |
| 19 | Repliement, fuite, densité spectrale, spectrogramme et vibrations | De [la FFT](../../Informatique/SignalProcessing/SignalProcessing-01-Le-Signal-Dans-Le-Domaine-Frequentiel-Python.ipynb) au [signal multidimensionnel](../../Informatique/SignalProcessing/SignalProcessing-06-Le-Signal-Multidimensionnel-Image-Python.ipynb) |
| 20 | Flots normalisants, diffusion, générateurs de Boltzmann et prévision probabiliste de Lorenz | Pour la prévision, comparer la dispersion d’une distribution prédite à celle de l’[ensemble de 11](PhysiqueML-11-EnKF-Lorenz96-Python.ipynb) |

Les exemples de Burgers de la série Numérique sont **sans viscosité**. Pour mesurer l’erreur sur l’équation visqueuse de 06, conservez la référence interne de ce carnet avec ses propres conditions initiales et aux limites.

### Comparer deux implémentations

Les expériences de cette page se lancent en Python. Pour les méthodes qui utilisent la dérivation automatique dans les exemples 05, 06, 07, 13 et 18, le critère de comparaison avec C# est la parité sémantique (`parity_level: semantic`). On compare la sortie à paramètres fixés, la fonction de perte et les gradients contrôlés par différences finies. Cette comparaison laisse chaque langage libre de son mode de calcul des dérivées.

## Ressources — tous niveaux

- [Filtrage avec PyMC](../../../Probas/PyMC/PyMC-16-Kalman-Filter.ipynb) et [filtrage avec Infer.NET](../../../Probas/Infer/Infer-16-Kalman-Filter.ipynb) pour retrouver le modèle linéaire gaussien sous deux formes.
- [Documentation de DeepXDE](https://deepxde.readthedocs.io/) pour les conditions aux limites et les transformations de sortie.
- [Sources et descriptions des figures](assets/readme/MANIFEST.md) pour retrouver les sorties du pendule et de Lorenz-96.

### Provenance et licences

La série s’appuie sur [Physics ML: The Classic Examples](https://github.com/ktgster/physics-informed-ml), diffusé sous licence MIT. Le README et les sources de référence sont conservés hors du dépôt. Les valeurs citées ici proviennent des exécutions enregistrées dans les carnets CoursIA. Des outils d’IA ont aidé à préparer ces supports, qui ont ensuite été relus et organisés pour l’enseignement. Les méthodes et exemples restent attribués à leurs auteurs d’origine.

La collection signale une adaptation de l’exemple « spiral » de [`torchdiffeq`](https://github.com/rtqichen/torchdiffeq). Toute reprise de cette adaptation doit conserver l’[avis de droit d’auteur de 2018 et la licence MIT du projet](https://github.com/rtqichen/torchdiffeq/blob/master/LICENSE), en plus des mentions de la collection.
