# Dynamiques — modèles du vivant et contrôles indépendants

[↑ Biologie](../README.md) · [Évolution](../Evolution/README.md) · [Neurones](../Neurones/README.md)

Cette sous-série étudie les populations et épidémies, les épidémies sur réseau, la transmission génétique, le passage de naissances aléatoires à leur limite déterministe, puis ce que des mesures permettent de dire de la loi qui les a produites. Elle confronte chaque modèle à des contrôles indépendants et à des contre-témoins, sur des données synthétiques. Le tableau du parcours indique les langages de chaque feuille.

## Comment reconnaître une trajectoire fausse ?

Sur le graphique, les proies se multiplient, les prédateurs suivent, puis les deux populations déclinent. La courbe recommence à tourner. Tout semble en ordre. Pourtant, dans l'un des essais du premier carnet, le programme finit par annoncer un effectif négatif. Avec un pas un peu plus fin, ce symptôme disparaît. **Comment savoir si le calcul est devenu fiable ?**

Pour le modèle proie-prédateur, on connaît une quantité qui doit rester constante tout au long du mouvement. Suivre sa valeur fait apparaître une dérive bien avant que le tracé devienne invraisemblable. En passant d'une population à un réseau, puis d'une génération à la suivante, vous apprendrez à chercher, pour chaque modèle, une propriété que le calcul est tenu de respecter.

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture). Si vous connaissez les équations différentielles, commencez par l'expérience du pas de temps. Si vous préférez les probabilités discrètes, entrez par les [deux graphes](#deux-graphes-de-même-degré-moyen) ou par le [calcul d'une génération](#une-génération-jusquau-point-fixe). Les sorties Python et C# permettent de comparer deux implémentations sur les mêmes questions.

## Parcours principal — Licence

| # | Notebook | Ce qu'on y apprend | Public | Pour approfondir |
|---|---|---|---|---|
| 01 | Populations et épidémies en [Python](Dynamiques-01-Populations-et-Epidemies-Python.ipynb) ou [C#](Dynamiques-01-Populations-et-Epidemies-CSharp.ipynb) · [Rust](Dynamiques-01-Populations-et-Epidemies-Rust.ipynb) | Choisir entre une solution exacte, un invariant et un calcul indépendant de la valeur finale. | Licence, équations différentielles | [Diviser le pas par deux](#autour-de-01--diviser-le-pas-par-deux) |
| 02 | Épidémies sur réseau en [Python](Dynamiques-02-Epidemies-sur-Reseau-Python.ipynb) ou [C#](Dynamiques-02-Epidemies-sur-Reseau-CSharp.ipynb) · [Rust](Dynamiques-02-Epidemies-sur-Reseau-Rust.ipynb) | Comprendre quand deux simulations d'un même phénomène aléatoire cessent de représenter les mêmes hypothèses. | Licence, probabilités et graphes | [Interpréter les écarts](#autour-de-02--ce-que-partagent-les-arêtes) |
| 03 | [Règles de transmission et cartes génétiques en Python](Dynamiques-03-Mendel-Sturtevant-Cartes-Geniques-Python.ipynb) · [Règles de transmission et cartes génétiques en C#](Dynamiques-03-Mendel-Sturtevant-Cartes-Geniques-CSharp.ipynb) · [Règles de transmission et cartes génétiques en Rust](Dynamiques-03-Mendel-Sturtevant-Cartes-Geniques-Rust.ipynb) | Retrouver un équilibre par calcul matriciel et tester l'additivité d'une distance sur une carte fictive. | Licence, matrices et probabilités discrètes | [Changer de limite](#quand-des-positions-restent-liées) |
| 04 | [Naissances aléatoires et limite déterministe en Python](Dynamiques-04-Croissance-Stochastique-Python.ipynb) | Confronter la moyenne de trajectoires aléatoires à son espérance exacte, avec une incertitude affichée et un contre-témoin. | Licence, probabilités et exponentielle | [Moyenne et fluctuations](#moyenne-et-fluctuations) |
| 05 | [Départager deux lois de croissance en Python](Dynamiques-05-Quelles-Donnees-Departagent-Python.ipynb) | Reconnaître un jeu de mesures qui ne peut pas trancher entre deux modèles, et en construire un qui le peut. | Licence, probabilités ; notions bayésiennes | [Quelles données départagent](#quelles-données-départagent-deux-lois) |

## Approfondissements — Licence avancée

### Autour de 01 — Diviser le pas par deux

Pour la croissance logistique, la population `N` se rapproche d'une capacité limite `K`. L'équation $dN/dt = rN(1-N/K)$ admet une solution explicite. On peut donc calculer l'écart maximal entre cette solution et les valeurs fournies par une méthode numérique. Faites une prédiction pour la dernière colonne avant de regarder la sortie d'Euler explicite.

| Pas de temps | 2 | 1 | 0,5 | 0,25 |
|---|---:|---:|---:|---:|
| Erreur maximale | 22,96 | 11,74 | 6,12 | 3,10 |

L'erreur est à peu près divisée par deux à chaque étape : les rapports mesurés vont de 1,92 à 1,98. C'est l'ordre un que le carnet retrouve par régression log-log, avec des pentes de 0,94 à 0,98. Avec le solveur à pas adaptatif réglé à `rtol = 1e-10`, l'écart maximal sur les 400 points de comparaison descend à environ $6{,}28\times10^{-8}$. L'exercice sur la méthode du point milieu propose de refaire le diagnostic avec un autre schéma.

Pour les proies $x$ et les prédateurs $y$ du système de Lotka-Volterra, on peut se passer d'une formule donnant les deux effectifs à chaque instant. Tant qu'ils sont positifs, la quantité suivante doit rester constante.

$$H(x,y)=\delta x-\gamma\ln x+\beta y-\alpha\ln y.$$

Avec un pas de 0,5, Euler sort du domaine positif au 31ᵉ pas et le logarithme cesse d'être défini. Avec un pas de 0,1, les effectifs restent positifs, mais la dérive relative maximale de $H$ atteint environ 15, soit 1 500 %. Aux pas de 0,02 et 0,004, cette dérive retombe respectivement à environ 0,98 et 0,16. Dans la sortie du solveur adaptatif, elle vaut environ $1{,}66\times10^{-10}$. Une trajectoire peut donc satisfaire la première exigence et manquer largement la seconde.

### Deux calculs pour une même limite

Le modèle SIR répartit une population fictive entre personnes susceptibles, infectieuses et retirées de la transmission. On peut lire le nombre final de personnes ayant traversé l'infection en intégrant les équations dans le temps. On peut aussi éliminer le temps et résoudre directement l'équation de la limite. Pour les conditions initiales du carnet, le nombre de susceptibles restants vérifie

$$S_{\infty}=S_0 e^{-R_0(N-S_{\infty})/N}.$$

Les deux calculs de $N-S_\infty$ donnent 892 646,0 et 892 646,2 sur un million. La fraction de personne rappelle que le modèle travaille avec des grandeurs continues. Le maximum simultané, environ 233 487 personnes infectieuses (23,35 % de la population) vers le jour 56, répond à une autre question. Même dans les exemples où l'effectif infectieux décroît dès le début, le cumul final reste positif.

### Autour de 02 — Ce que partagent les arêtes

Le deuxième carnet abandonne le mélange homogène. Sur un graphe, un premier programme traite les événements dans l'ordre de leurs dates. Un second tire les liens conservés puis regroupe les sommets reliés à l'aide d'une structure d'ensembles disjoints (*union-find*). La seconde approche, appelée percolation de liens, ignore les dates.

Quand les transmissions sur les arêtes sont indépendantes, les deux programmes donnent des moyennes proches. Si les arêtes issues du même sommet partagent une horloge de guérison, leurs résultats deviennent dépendants. Les écarts maximaux à la percolation changent d'échelle dans les deux langages.

| Hypothèse du simulateur temporel | Écart maximal en Python | Écart maximal en C# |
|---|---:|---:|
| Tirages indépendants par arête | 0,0136 | 0,0142 |
| Horloge commune aux arêtes d'un sommet | 0,1645 | 0,1490 |

Les générateurs aléatoires diffèrent. L'observation qui se répète est l'augmentation de l'écart quand l'indépendance disparaît. Cette comparaison porte sur les simulations du carnet. Elle ne suffit pas à établir une borne valable pour tout graphe.

### Deux graphes de même degré moyen

Imaginez un anneau 4-régulier où chaque sommet rejoint ses deux voisins de part et d'autre. Beaucoup de chemins courts reviennent vers des sommets déjà visités. Une formule de seuil fondée sur les moments des degrés donne ici environ 0,3333. Elle suppose une structure localement semblable à un arbre, que les triangles de l'anneau mettent en défaut.

À $T=0{,}60$, les sorties Python donnent une fraction moyenne de 2,97 % dans l'amas mesuré sur l'anneau, contre 88,0 % sur un graphe aléatoire de même degré moyen, quatre. En C#, on lit 3,02 % et 87,5 %. Le degré moyen est identique, la distribution des degrés et la disposition des liens diffèrent. Les exercices invitent à examiner la distribution des tailles, à situer un seuil par dichotomie et à étudier les effets de la géométrie du graphe.

### Une génération jusqu'au point fixe

Dans le troisième carnet, le temps avance par générations. Le produit de deux formes linéaires donne pour deux hétérozygotes les proportions 0,25, 0,50 et 0,25. Une énumération des quatre issues équiprobables retrouve cette règle de Mendel et le rapport rouges/blancs de 3,0 ; le contrôle de distributivité mesure un écart maximal de 0,0. Le même calcul permet de chercher les populations qui restent inchangées.

À partir des proportions 0,50, 0,20 et 0,30, la première génération donne 0,36, 0,48 et 0,16. La suivante reproduit exactement cette dernière distribution. C'est un point fixe de Hardy-Weinberg. Attention à la convention de la matrice symétrique du carnet. Les trois proportions s'écrivent $p,2q,r$. Pour vérifier $q^2=pr$, il faut donc prendre **la moitié** de la proportion centrale. Pour 0,36 : 0,48 : 0,16, $q^2=pr=0,0576$ ; le carnet vérifie aussi la population d'équilibre 0,49 : 0,42 : 0,09, où les deux membres valent 0,0441.

### Quand des positions restent liées

Pour six positions, le carnet confronte les distributions successives à l'équilibre de Robbins-Geiringer. Dans un exemple, la distance à la distribution produit descend de 0,96875 à 0,064366 en douze générations. Dans un autre, deux positions ne sont jamais séparées. La distance au produit complet reste alors à 0,5. En regroupant les positions inséparables, on retrouve une convergence vers un produit **par blocs**. Au quarantième tour, le calcul en fractions exactes donne une distance d'environ $3{,}2\times10^{-7}$ à cette nouvelle limite.

La question de la carte génétique de Sturtevant se lit avec le même souci des hypothèses. Pour trois positions ordonnées, les deux petites distances doivent s'additionner pour donner la grande. Sur la carte synthétique du carnet, le résidu d'additivité d'une fréquence de séparation vaut zéro dans le modèle à coupure unique et −0,199788 (environ −0,20) dans le modèle de Poisson. Retrouver l'ordre global devient plus facile que départager les trois positions très rapprochées. Les taux de réussite des méthodes comparées décrivent cette disposition particulière.

### Moyenne et fluctuations

Le quatrième carnet revient à une seule population, mais les naissances y arrivent une par une, à des instants aléatoires. Chaque individu donne naissance au taux $\lambda = 0{,}4$, sans décès ; une trajectoire avance d'événement en événement, sans pas de temps à choisir. La moyenne de ces trajectoires est comparée à $n_0 e^{\lambda t}$. Comme le taux est linéaire, cette exponentielle est exactement l'espérance du processus, même pour une petite population. Un écart mesuré n'est donc que du bruit d'échantillonnage, et il se juge en erreurs standard. À la date finale $t = 3$, avec 600 trajectoires par taille :

| Population initiale | 10 | 50 | 200 |
|---|---:|---:|---:|
| Écart de la moyenne normalisée à l'exponentielle | +0,0506 | +0,0150 | +0,0044 |
| Écart en erreurs standard | +1,38 | +0,90 | +0,55 |

Le contre-témoin simule un taux de 0,6 pour 50 individus au départ et garde la référence à 0,4 : la moyenne normalisée atteint 6,04 au lieu de 3,32, à 84,6 erreurs standard. Le contrôle sait donc échouer. Avec une capacité limitée, le taux ne serait plus linéaire et l'exponentielle ou la logistique ne donneraient plus nécessairement la moyenne exacte.

### Quelles données départagent deux lois

La loi logistique et la loi de Gompertz partent du même effectif et atteignent le même plafond ; elles ne diffèrent que par la façon de ralentir. Le cinquième carnet simule des mesures bruitées à partir de la loi de Gompertz, les place de deux façons, puis ajuste les deux lois avec PyMC sans leur dire laquelle est la vraie. La comparaison retire chaque point à son tour et regarde quel modèle l'aurait le mieux prédit ; l'`elpd` résume cette qualité de prédiction.

| Douze mesures | Écart d'`elpd` entre les lois | Ce qu'on apprend |
|---|---:|---|
| au plateau, $t$ de 30 à 40 | 0,07 ± 0,04 | la capacité, presque rien sur la vitesse ; les lois ne sont pas départagées |
| pendant la montée, $t$ de 0 à 16 | 5,65 ± 2,12 | capacité, effectif initial et vitesse ; la loi de Gompertz est départagée |

Réajuster réellement les deux lois en retirant chaque point confirme le second écart (5,94 ± 2,28), et des mesures simulées avec la loi logistique inversent le verdict. Ajustée à tort, une loi peut placer la capacité près du double de sa valeur, sans qu'aucun diagnostic d'échantillonnage ne le signale.

### Résultats complémentaires des carnets

- **01 — seuil SIR** : pour les paramètres illustratifs, $R_0=2{,}5$ ; sous le seuil, les exemples à $R_0=0{,}6$ et $0{,}9$ donnent malgré tout des tailles finales de 25 et 98,6 personnes. Le carnet compare ces valeurs à l'approximation $I_0/(1-R_0)$.
- **02 — anneau et taille finie** : le contre-témoin examine les points de coupure, leur nombre attendu $n(1-T)^3$ et l'effet de la taille du réseau ; à $T=0{,}90$, un grand amas peut réapparaître dans le réseau fini sans établir une transition dans la limite de taille infinie.
- **03 — recombinaison et carte** : dans l'exemple à six locus, l'entropie passe de 0,693147 à 4,147054 en douze tours, pour un maximum de $6\ln 2 = 4{,}158883$. La distance au produit par blocs après quarante tours vaut environ $3{,}2\times10^{-7}$ en fractions exactes, contre $2{,}44\times10^{-6}$ en flottants. Sur la disposition synthétique étudiée, les taux de reconstruction exacte à mille progénies sont compris entre 0,80 et 0,92 selon le critère à coupure unique ; sous Poisson, ils sont de 0,66 pour la longueur totale, contre 0,41 et 0,44 pour les deux autres critères. Ces valeurs ne caractérisent pas les méthodes en général.

### Limites des modèles et exercices

- **Dynamiques-01** : les modèles sont déterministes, à population homogène et mélange parfait ; les paramètres sont illustratifs, pas des estimations biologiques. Les exercices comparent le point milieu à Euler, examinent la conservation de l'invariant et situent le pic infectieux.
- **Dynamiques-02** : le graphe simulé n'intègre ni communautés, ni distances géographiques, ni corrélations de degrés ; la comparaison ne tranche pas quelle horloge décrit une infection réelle. Les exercices portent sur la distribution des tailles, la recherche d'un seuil et l'ajout d'arêtes à l'anneau.
- **Dynamiques-03** : les distributions sont synthétiques ; sélection, mutation et dérive ne sont pas simulées. Les deux modèles de coupure sont construits dans le carnet ; leur comparaison ne constitue pas un résultat attribué à la source de la règle de distance. Le test de l'équilibre sur trois jeux de croisements n'en est pas une preuve. Les taux de reconstruction décrivent la disposition de six gènes étudiée, non les performances générales des critères. Les exercices explorent une génération suivante, une recombinaison à un locus et la relation d'entre sur un chromosome.
- **Dynamiques-04** : naissances seules, sans décès ni capacité limite ; les paramètres sont fictifs. La bande à 95 % vaut point par point, pas pour toute la courbe, et le seuil de trois erreurs standard reste indicatif. Les exercices comptent les naissances d'une trajectoire, séparent dispersion et erreur standard, puis mesurent l'effet d'un taux plus faible.
- **Dynamiques-05** : une seule graine et un jeu simulé par cas ; la forme du bruit est connue des modèles, et aucune donnée expérimentale n'est utilisée. Les exercices localisent le point d'inflexion de chaque loi, conçoivent un calendrier de mesure et renforcent le bruit.

## Installation — Pratique

Depuis la racine du dépôt, ouvrez le dossier dans JupyterLab. Les données sont simulées, sans téléchargement de relevés ni besoin de processeur graphique.

```bash
python -m pip install jupyterlab ipykernel numpy scipy matplotlib pymc arviz
python -m jupyter lab MyIA.AI.Notebooks/SciencesCalcul/Biologie/Dynamiques
# Ou ouvrir directement un carnet Python :
jupyter lab MyIA.AI.Notebooks/SciencesCalcul/Biologie/Dynamiques/Dynamiques-01-Populations-et-Epidemies-Python.ipynb
jupyter lab MyIA.AI.Notebooks/SciencesCalcul/Biologie/Dynamiques/Dynamiques-02-Epidemies-sur-Reseau-Python.ipynb
jupyter lab MyIA.AI.Notebooks/SciencesCalcul/Biologie/Dynamiques/Dynamiques-03-Mendel-Sturtevant-Cartes-Geniques-Python.ipynb
jupyter lab MyIA.AI.Notebooks/SciencesCalcul/Biologie/Dynamiques/Dynamiques-04-Croissance-Stochastique-Python.ipynb
jupyter lab MyIA.AI.Notebooks/SciencesCalcul/Biologie/Dynamiques/Dynamiques-05-Quelles-Donnees-Departagent-Python.ipynb
```

Choisissez `python3` pour les versions Python. Pour les trois versions C#, préparez le [noyau .NET Interactive](../../../../docs/reference/kernels-runtime.md) et sélectionnez `.net-csharp`. Elles utilisent la bibliothèque standard de .NET. Le premier carnet C# rend notamment visibles les étapes du solveur adaptatif. Dynamiques-01 est déterministe sans graine ; les carnets Python 02 à 05 fixent leurs graines pour rejouer leurs nombres à l'identique dans le même environnement. Dans les essais aléatoires, notez le générateur et la graine avant de comparer les sorties, notamment entre langages.

## Pour aller plus loin — Recherche

Trois questions donnent une suite au travail de contrôle. Quand la moyenne d'un ensemble de trajectoires aléatoires se rapproche-t-elle de la solution déterministe ? Quelles données faudrait-il pour distinguer deux hypothèses donnant la même taille finale ? Sur la carte synthétique, peut-on exprimer l'incertitude sur l'ordre des positions au lieu de choisir une unique permutation ?

Le carnet 04 répond au premier problème dans le cas linéaire, où la solution déterministe est exactement l'espérance. Ajouter des décès et une capacité limitée rompt cette égalité : la simulation stochastique de Gillespie permet alors de mesurer l'écart. Le carnet 05 répond au deuxième sur des mesures simulées, avec [l'inférence bayésienne avec PyMC](../../../Probas/PyMC/README.md) ; la question reste entière pour des relevés réels. La [dynamique des réplicateurs](../../../GameTheory/Dynamics/README.md) introduit un mécanisme de sélection absent du modèle de transmission du carnet 03.

## Ressources

- [Méthodes numériques en physique](../../Physique/Numerique/README.md) pour retrouver les questions d'ordre et de conservation.
- [Recherche sur les graphes](../../../Search/README.md) pour les parcours et les composantes connexes.
- [Biologie](../README.md) pour la démarche commune et [catalogue](../../../../COURSE_CATALOG.generated.md) pour les noyaux et les états d'exécution.
