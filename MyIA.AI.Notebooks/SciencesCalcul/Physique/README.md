---
pagetitle: "Physique — des modèles aux calculs vérifiables"
---

[↑ Parcours de notebooks](../../README.md)

# Physique — de la loi au calcul, du calcul à la mesure

Comment savoir si un calcul physique représente bien le phénomène annoncé ? Cette famille part de lois de conservation, de symétries, d'intégrales de Feynman et d'états quantiques pour construire des calculs dont on peut examiner les hypothèses, les références et les limites. Une solution analytique, une identité symbolique, une simulation et la reproduction d'un résultat publié apportent des contrôles différents : apprendre à les distinguer fait partie du cours.

Le parcours s'adresse aux étudiants en physique, mathématiques appliquées et informatique scientifique, ainsi qu'aux enseignants qui cherchent des expériences calculables. Python et les bases du calcul différentiel suffisent pour la branche numérique ; les autres portes indiquent leurs prérequis propres. Vous apprendrez à passer d'une équation à une discrétisation, à relier symétrie et conservation, à comparer des voies de calcul indépendantes et à dire précisément ce qu'un résultat établit.

Une partie des carnets a un jumeau en C#, et parfois en Rust. Un jumeau n'est pas une traduction : il refait le calcul sans bibliothèque externe, avec sa propre arithmétique, et compare ses verdicts à ceux du carnet Python. C'est un contrôle de plus, par une seconde implémentation sans code commun ; il sert aussi d'entrée à qui programme dans l'un de ces langages.

## Comment lire ce README — Découverte

Le principe [« Choisir sa vitesse de lecture »](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture) distingue entrée dans le sujet, approfondissements et recherche.

- **Vous découvrez** : choisissez une question dans la table du parcours principal. Numérique offre une première expérience concrète : une équation, un choc et des schémas à comparer.
- **Vous approfondissez** : la section « Sous-séries » dit ce que contient chaque dossier, et « Approfondissements » relie les branches entre elles. Jauge et Intégrales se suivent dans l'ordre de leurs numéros ; Information quantique s'ouvre à qui connaît l'algèbre linéaire.
- **Vous explorez des fondements** : Constructeur et Chaînes interrogent la formulation des lois et le statut de leurs conséquences. Leur lecture demande de séparer modèle illustratif, résultat démontré et conjecture.
- **Vous programmez en C# ou en Rust** : les jumeaux sont liés à côté du carnet Python dans chaque table locale. La section « Approfondissements » dit ce qu'ils changent au contrôle, et « Installation » donne leurs noyaux.

Aucune séquence n'est imposée entre les branches. Les numéros des carnets décrivent une progression à l'intérieur de chaque sous-série ; les README locaux portent les arcs, les prérequis et les exercices de chaque parcours.

### Entrer par la physique ou par le calcul

Les six branches initiales ont rejoint SciencesCalcul avec leurs problèmes propres. Numérique traite l’approximation des lois d’évolution. Jauge part des symétries, Intégrales de valeurs à retrouver par plusieurs calculs. L’information quantique étudie notamment comment reconnaître l’intrication. Les deux parcours de fondements demandent une autre forme de lecture. Dans Constructeur, traduisez une loi en tâche possible ou impossible. Dans Chaînes, commencez par reproduire une énumération et soulignez ce que la prépublication utilisée comme source laisse ouvert.

Deux itinéraires relient ces branches. [Les longueurs](Echelles/Echelles-01-Echelle-Longueurs-Planck-Univers-Observable-Python.ipynb) et [les durées](Echelles/Echelles-02-Echelles-Temps-Physique-Python.ipynb) apprennent à choisir une unité et à comparer des ordres de grandeur. PhysiqueML reprend des modèles physiques pour étudier une approximation apprise ou l’effet d’une observation. On peut y revenir après les volumes finis ou après le cours d’apprentissage automatique.

### Suivre les modèles de Burgers à travers plusieurs méthodes

Une onde se raidit jusqu’à former un choc. Dans [le problème de Burgers](Numerique/Numerique-01-Burgers-Volumes-Finis-Python.ipynb), découpez le domaine en cellules et comptabilisez ce qui passe d’une cellule à la suivante. Le flux qui quitte une cellule entre dans sa voisine. Ce bilan donne une première raison de faire confiance au calcul. Il ne garantit pas encore que le choc arrive au bon endroit.

Avec [les schémas du second ordre](Numerique/Numerique-01b-Schemas-Ordre-Deux-MUSCL-Richtmyer-Python.ipynb), raffinez le maillage avant et après la formation du choc. L’ordre observé sur la partie lisse se dégrade au voisinage de la discontinuité. Pour interpréter une erreur globale, il faut savoir à quel instant et sur quelle région elle a été mesurée.

La [physique apprise](PhysiqueML/README.md) introduit un terme diffusif. On passe de l’équation de Burgers sans viscosité à sa version visqueuse. Le [problème direct](PhysiqueML/PhysiqueML-06-PINN-Forward-Python.ipynb) entraîne un réseau à satisfaire les conditions imposées et l’équation en des points choisis. Pour mesurer son erreur, utilisez la référence de Cole–Hopf et le solveur classique du même carnet, qui traitent tous deux la version visqueuse. Dans le [problème inverse](PhysiqueML/PhysiqueML-07-PINN-Inverse-Python.ipynb), une partie des paramètres est inconnue. Quelles observations permettraient de distinguer deux valeurs qui donnent des profils voisins ?

Enfin, les [filtres de Kalman](PhysiqueML/PhysiqueML-10-Kalman-EKF-Python.ipynb) et le [filtre d’ensemble sur Lorenz 96](PhysiqueML/PhysiqueML-11-EnKF-Lorenz96-Python.ipynb) intègrent les observations successives à la simulation. Lisez-les avec [les modèles dynamiques de Probas](../../Probas/PyMC/README.md). Le calcul alterne la prévision donnée par la loi d’évolution et sa correction par une observation incertaine.

## Parcours principal — choisir une question, de la Licence à la Recherche

| Question | Parcours ou carnet d'entrée | Ce qu'on y apprend | Prérequis et public | Pour approfondir |
|---|---|---|---|---|
| Comment une loi de conservation produit-elle un choc ? | [Numérique](Numerique/README.md) → [Burgers et volumes finis](Numerique/Numerique-01-Burgers-Volumes-Finis-Python.ipynb) | Caractéristiques, solutions faibles, vitesse de choc, flux de Godunov et de Rusanov, ordre de convergence mesuré. | Licence : Python, dérivées partielles et intégration ; jumeau C#. | Le palier [Numérique-01b](Numerique/Numerique-01b-Schemas-Ordre-Deux-MUSCL-Richtmyer-Python.ipynb) : ce que l'ordre deux ajoute, et où il disparaît. [Numérique-02](Numerique/Numerique-02-Maxwell-Relativiste-Volumes-Finis-C-Python.ipynb) : mesurer un solveur C dont les équations sont prouvées ailleurs. |
| Que permet de déduire une symétrie ? | [Jauge](Jauge/README.md) → [Théorème de Noether](Jauge/Jauge-01-Theoreme-Noether-Python.ipynb) | Conservation, covariance locale U(1) et SU(2), variables de lien, plaquettes et boucles de Wilson. | Licence avancée puis Master : mécanique lagrangienne, nombres complexes et matrices ; jumeaux C# des trois premiers carnets. | Du calcul symbolique au Monte Carlo sur réseau, puis aux spineurs de [Jauge-04](Jauge/Jauge-04-Points-Spineurs-Twisteurs-Python.ipynb) et aux structures complexes de [Jauge-05](Jauge/Jauge-05-Twisteurs-Euclidiens-Modele-Standard-Python.ipynb). |
| Comment calculer et contrôler une intégrale de Feynman ? | [Intégrales](Integrales/README.md) → [Triangle scalaire](Integrales/Integrales-01-Triangle-Scalaire-Python.ipynb) | Représentations paramétriques, quadratures de haute précision, valeurs spéciales, divergence ultraviolette et structure elliptique. | Licence avancée puis Master : intégrales multiples ; la première amplitude est construite dans le carnet. Chaque carnet a un jumeau C#. | Relier le sunrise à sa courbe elliptique et à ses périodes ; refaire le calcul sans précision arbitraire dans les jumeaux. |
| Comment tester l'intrication d'un état mixte par le calcul ? | [Information quantique](InformationQuantique/README.md) → [Werner, PPT, distillabilité](InformationQuantique/InfoQuant-01-Intrication-Werner-PPT-Distillation-Python.ipynb) | États mixtes et purification, critère PPT, seuils de distillabilité des états de Werner, canaux à rupture d'intrication. Chaque seuil cité est recalculé sur des matrices explicites. | Licence avancée et Master : algèbre linéaire, numpy ; jumeau C# du premier carnet. | [InfoQuant-02](InformationQuantique/InfoQuant-02-Trois-Copies-Werner-Distillabilite-Python.ipynb) : la question trois-copies du trou de distillabilité, face à un préprint 2026. |
| Peut-on formuler une loi comme une tâche impossible ? | [Constructeur](Constructeur/README.md) → [Les lois comme tâches](Constructeur/Constructeur-01-Lois-Comme-Taches-Python.ipynb) | Tâches, constructeurs, conservation, non-clonage et témoin de non-classicité dans un modèle jouet. | Licence : Python de base ; notions de qubit pour la dernière partie. Jumeaux C# et Rust. | Discuter ce que l'exemple de médiateur permet d'inférer. |
| Comment examiner un programme physique fondé sur un axiome informationnel ? | [Chaînes](Chaines/README.md) → [Intrication et constante de structure fine](Chaines/Chaines-01-Axiome-Intrication-Constante-Structure-Fine-Python.ipynb) | Rejouer une énumération, examiner une valeur candidate et distinguer résultats mesurés, cités et ouverts. | Recherche : algèbre linéaire, notions d'intrication, lecture critique d'une prépublication. La plupart des carnets ont un jumeau C#, une partie aussi un jumeau Rust. | Suivre la source chapitre par chapitre : groupes des rotations et de Lorentz, spin, symétries discrètes, jusqu'au groupe de jauge du modèle standard dans [Chaînes-16](Chaines/Chaines-16-Invariance-Jauge-Groupe-Face-Python.ipynb). |
| Comment comparer des grandeurs physiques sur plusieurs ordres de grandeur ? | [Échelles](Echelles/README.md) → [Échelles-01 — longueurs, de Planck à l'univers observable](Echelles/Echelles-01-Echelle-Longueurs-Planck-Univers-Observable-Python.ipynb) | Recalculer des échelles, distinguer mesures et positions symboliques, puis étudier unités, rapports sans dimension et lois d'échelle. | Licence : Python, logarithmes et calcul numérique ; les prérequis propres à chaque carnet sont indiqués dans le README d'Échelles. | L'arc prévu de dix carnets, dont six sont disponibles, ses dépendances et les limites de chaque étape sont détaillés dans [Échelles](Echelles/README.md). |
| Quels outils mathématiques une méthode apprise doit-elle contrôler ? | [PhysiqueML](PhysiqueML/README.md) → [PhysiqueML-00 — Révision mathématique](PhysiqueML/PhysiqueML-00-Revue-Mathematique-Python.ipynb) | Rejouer SVD, moindres carrés, EDO, différences finies, FFT, conditionnement et autodiff, en confrontant chaque résultat à un témoin. | Licence avancée : Python, NumPy, PyTorch, algèbre linéaire et dérivation. | La cartographie des méthodes, leurs socles et leurs limites sont détaillées dans [PhysiqueML](PhysiqueML/README.md). |

## Repères détaillés — sous-séries

### Numérique — Licence

[Numérique](Numerique/README.md) mesure ce qu'un solveur fait réellement. [Numérique-01](Numerique/Numerique-01-Burgers-Volumes-Finis-Python.ipynb) traite l'équation de Burgers : formation du choc, condition de Rankine-Hugoniot, schémas de Godunov et de Rusanov comparés à la solution exacte, ordre de convergence mesuré par régression ; son jumeau C# rejoue les mêmes mesures et s'arrête si l'une s'écarte du carnet Python. Le palier [Numérique-01b](Numerique/Numerique-01b-Schemas-Ordre-Deux-MUSCL-Richtmyer-Python.ipynb) passe aux schémas d'ordre deux, MUSCL-Hancock et Richtmyer : l'ordre deux existe sur une solution lisse, s'effondre sur un choc, et ne se voit pas non plus sur la raréfaction que l'on croyait être son terrain d'essai. [Numérique-02](Numerique/Numerique-02-Maxwell-Relativiste-Volumes-Finis-C-Python.ipynb) compile un fichier C d'un dépôt amont, pris à une empreinte épinglée, et en mesure la conservation, la vitesse de propagation et l'ordre. Chaque carnet sépare par écrit ce qui est mesuré, ce qui est rapporté et ce qui demanderait une preuve.

### Jauge — Licence avancée et Master

[Jauge](Jauge/README.md) suit un arc : une symétrie continue donne une quantité conservée ([Jauge-01](Jauge/Jauge-01-Theoreme-Noether-Python.ipynb)), rendue locale elle impose un champ de jauge ([Jauge-02](Jauge/Jauge-02-Invariance-Jauge-U1-SU2-Python.ipynb)), et posé sur un réseau ce champ devient calculable ([Jauge-03](Jauge/Jauge-03-Action-Wilson-Confinement-Python.ipynb)). [Jauge-04](Jauge/Jauge-04-Points-Spineurs-Twisteurs-Python.ipynb) ouvre un contrepoint géométrique : SU(2) comme double revêtement des rotations, et la relation d'incidence des twisteurs. [Jauge-05](Jauge/Jauge-05-Twisteurs-Euclidiens-Modele-Standard-Python.ipynb) continue ce contrepoint du côté euclidien : une sphère de structures complexes sur $\mathbb{R}^4$, et la table de poids d'une génération. Chaque identité est établie par écrit, symboliquement ou sous forme close, contrôlée numériquement contre un seuil annoncé, puis confrontée à un contre-témoin construit pour échouer. Les trois premiers carnets ont un jumeau C# : celui de Jauge-02 travaille en rationnels exacts, et l'écart d'invariance y vaut exactement zéro.

### Intégrales — Licence avancée et Master

[Intégrales](Integrales/README.md) calcule des intégrales à boucles en haute précision : le [triangle scalaire](Integrales/Integrales-01-Triangle-Scalaire-Python.ipynb), le [sunrise à masses égales](Integrales/Integrales-02-Sunrise-Masses-Egales-Python.ipynb), la [bulle](Integrales/Integrales-03-Bulle-Premiere-Divergence-Python.ipynb), première intégrale qui diverge, puis la [courbe elliptique du sunrise](Integrales/Integrales-04-Sunrise-Courbe-Elliptique-Python.ipynb). La sous-série pratique trois règles : valider un outil contre une valeur connue avant de s'en servir, ne chercher une constante que dans un ensemble déclaré à l'avance, exiger d'un contrôle qu'il sache échouer. Chaque carnet a un jumeau C# qui se passe de précision arbitraire, en entiers à échelle fixe ou en double précision, et nomme ce que la méthode ne tient plus à cette précision.

### Information quantique — Licence avancée et Master

[Information quantique](InformationQuantique/README.md) s'ouvre avec [InfoQuant-01](InformationQuantique/InfoQuant-01-Intrication-Werner-PPT-Distillation-Python.ipynb). Le carnet construit les objets de l'intrication des états mixtes avec numpy seul : purification, décomposition de Schmidt, états de Werner, transposition partielle, témoins de distillabilité, matrice de Choi d'un canal. Chaque seuil est retrouvé numériquement avant d'être comparé à sa source, et les questions ouvertes rencontrées en chemin sont nommées ; un jumeau C# accompagne ce premier carnet. [InfoQuant-02](InformationQuantique/InfoQuant-02-Trois-Copies-Werner-Distillabilite-Python.ipynb) prend l'une d'elles — des Werner NPT que rien ne distille à une copie — et la confronte à trois copies : le critère y devient une forme matricielle calculable, dont le carnet vérifie le minimiseur exact d'un préprint 2026 et mesure la frontière que des milliers de tirages ne franchissent pas.

### Constructeur — Licence

[Constructeur](Constructeur/README.md) est la sous-série conceptuelle. [Constructeur-01](Constructeur/Constructeur-01-Lois-Comme-Taches-Python.ipynb) présente la théorie du constructeur, qui énonce les lois comme des tâches possibles ou impossibles : la conservation de l'énergie devient l'impossibilité d'un moteur perpétuel, l'information se définit par ce que son support permet de copier. Le carnet se termine par un témoin de non-classicité simulé sur deux qubits. Ses jumeaux C# et Rust rendent les mêmes nombres, avec des valeurs propres calculées à la main.

### Chaînes — Recherche

[Chaînes](Chaines/README.md) lit un programme récent de physique de l'information, le compendium *Chain Theory* (2026), une prépublication non relue. Chaque carnet applique le même patron. Ce que le carnet rejoue lui-même est **mesuré**, ce qu'il reprend de la source est **cité**, et ce que la source ne prouve pas est listé comme **ouvert**. [Chaînes-01](Chaines/Chaines-01-Axiome-Intrication-Constante-Structure-Fine-Python.ipynb) rejoue l'énumération qui mène à une valeur candidate de la constante de structure fine, et vérifie en chemin que le lien de type $(2,3)$ porte l'hypercharge.

Les carnets suivants prennent la source chapitre par chapitre. La mécanique quantique d'abord : règle de Born et unitarité, mesure, indiscernabilité, énergie, intégrale de chemin, fonction de Wigner, corollaires. Puis l'espace-temps et ses symétries : coordonnée d'ordre, [groupe des rotations](Chaines/Chaines-10-Groupe-Rotations-Automorphismes-Directions-Python.ipynb) dérivé des directions, [groupe de Lorentz](Chaines/Chaines-11-Groupe-Lorentz-Signature-Un-Contre-Trois-Python.ipynb) et signature un contre trois, boosts et unité, [spin et groupe spin-c](Chaines/Chaines-13-Spin-Helicite-Groupe-Spin-C-Python.ipynb), [parité, conjugaison de charge, renversement du temps et CPT](Chaines/Chaines-14-P-C-T-Et-CPT-Python.ipynb), jusqu'au [théorème d'ordre](Chaines/Chaines-15-Theoreme-D-Ordre-Python.ipynb) qui clôt la quatrième partie de la source. [Chaînes-16](Chaines/Chaines-16-Invariance-Jauge-Groupe-Face-Python.ipynb) ouvre la cinquième : l'invariance de jauge lue comme la clause connue de l'axiome, et le groupe de jauge du modèle standard lu comme le groupe de face d'un lien, la tranche $S(U(2) \times U(3))$.

Les énoncés principaux y sont le plus souvent des théorèmes conditionnels ; la signature un contre trois, au carnet 11, est le premier de cet arc que la source donne comme théorème établi. Avec l'intégrale de chemin, la sous-série rencontre son premier objet que la source déclare ouvert ; au carnet 16, elle mesure un écart entre une phrase de la source et l'objet que le carnet sait construire. La plupart des carnets ont un jumeau C#, une partie aussi un jumeau Rust, sans dépendance externe.

### Échelles — Licence, avec prolongements vers le Master

[Échelles](Echelles/README.md) organise un parcours de dix carnets : des longueurs et durées aux masses, unités naturelles, rapports sans dimension, analyse dimensionnelle, lois d'échelle, températures, cosmologie et flot de renormalisation. Le README local donne pour chacun une portée et des prérequis, et distingue le premier carnet disponible des étapes encore à construire.

[Échelles-01](Echelles/Echelles-01-Echelle-Longueurs-Planck-Univers-Observable-Python.ipynb) recalcule des longueurs depuis des constantes sourcées, distingue les tailles mesurées des positions symboliques et confronte le niveau de preuve d'une source à une référence indépendante. Il sert de point d'entrée au parcours, sans prétendre couvrir les carnets suivants.

L'arc, les dépendances, les références et les conditions d'exécution sont documentés dans le [README d'Échelles](Echelles/README.md).

### PhysiqueML — Licence avancée et Master

[PhysiqueML](PhysiqueML/README.md) est la sous-série d'apprentissage informé par la physique. Sa [cartographie](PhysiqueML/README.md) rattache les méthodes d'un dépôt amont sous licence MIT aux socles déjà présents dans CoursIA — signal et transformée de Fourier, volumes finis, systèmes dynamiques, filtrage bayésien, représentation spectrale — et distingue ce qui reste à construire : chaque lien est un témoin de comparaison, pas une duplication. [PhysiqueML-00 — Révision mathématique](PhysiqueML/PhysiqueML-00-Revue-Mathematique-Python.ipynb) ouvre la série par les outils que ces méthodes partagent : décomposition en valeurs singulières, moindres carrés, équations différentielles ordinaires, différences finies, transformée de Fourier, conditionnement gaussien et différentiation automatique. Les résultats y sont confrontés à un témoin analytique ou numérique, et le carnet énonce ce que l'expérience permet de conclure, y compris lorsque la méthode sous-performe.

## Méthode — comment la série applique le contrat

La série applique le [contrat des cinq points du hub](../README.md#méthode--le-contrat-des-cinq-points). Le calcul s'écrit à partir de l'équation (discrétisation, quadrature, énumération), ou s'appuie sur un outil validé d'abord contre une valeur connue. Le contrôle indépendant prend la forme d'une solution exacte, d'une valeur de référence ou d'un jumeau C# ou Rust sans code commun. Jauge et Intégrales exigent que le contrôle sache échouer. Numérique et Chaînes séparent par écrit ce qui est mesuré de ce qui est repris d'une source. Quand un énoncé Lean est en jeu, le carnet dit ce que la preuve ne couvre pas (voir [Preuve et code](#preuve-et-code--ce-quun-énoncé-formel-couvre)).

## Approfondissements — Licence avancée et Master

Cette section relie les branches. Les approfondissements propres à chaque sous-série sont dans son README ; l'arc Échelles est détaillé dans les repères ci-dessus.

### Conservation : de l'identité continue au calcul discret

[Jauge-01](Jauge/Jauge-01-Theoreme-Noether-Python.ipynb) étudie un oscillateur isotrope dans le plan. L'invariance par rotation conduit à la conservation du moment angulaire ; une anisotropie fournit un contre-exemple qui montre le rôle de cette hypothèse. Le calcul symbolique et la trajectoire numérique répondent à deux questions complémentaires : quelle identité suit du modèle, et avec quelle précision l'intégrateur la respecte-t-il ?

[Numérique-01](Numerique/Numerique-01-Burgers-Volumes-Finis-Python.ipynb) part de l'équation de Burgers sous forme conservative. Lorsque les caractéristiques se croisent, la solution classique laisse place à une solution faible avec un choc. La condition de Rankine-Hugoniot fixe sa vitesse : pour un état gauche égal à 1 et un état droit nul, elle vaut 0,5. Les flux de Godunov et de Rusanov sont alors comparés à cette référence.

À résolution finie, un choc numérique est étalé : cette diffusion ne suffit pas à déclarer le schéma incorrect. On examine la position du choc, l'erreur en norme L1, le pas de temps sous condition CFL et le comportement quand le maillage est raffiné. Le carnet distingue les propriétés démontrées des contrôles empiriques du code.

Le palier [Numérique-01b](Numerique/Numerique-01b-Schemas-Ordre-Deux-MUSCL-Richtmyer-Python.ipynb) montre qu'une mesure peut aussi corriger ce qu'on avait écrit. Le README de Numérique annonçait que la raréfaction serait le bon terrain pour voir l'ordre deux. Le carnet valide d'abord ses instruments, dont un contre-témoin de masse construit pour échouer, étalonne ses schémas sur un cas à ordre connu, puis mesure : aucun schéma ne dépasse l'ordre 1 sur la raréfaction. L'ordre deux se voit sur une solution lisse, et seulement avant le temps de formation du choc : au-delà, le point fixe qui calcule la référence refuse de servir, et le carnet le constate au lieu de le supposer.

### Jauge locale : préserver la structure en changeant de représentation

Dans [Jauge-02](Jauge/Jauge-02-Invariance-Jauge-U1-SU2-Python.ipynb), une phase qui dépend de la position fait apparaître un terme supplémentaire dans la dérivée ordinaire. Le champ de jauge permet de construire une dérivée covariante. Le passage à SU(2) introduit des matrices qui ne commutent pas et un terme d'auto-interaction. Les contrôles confrontent les identités attendues à des exemples numériques et à un contre-témoin abélien.

[Jauge-03](Jauge/Jauge-03-Action-Wilson-Confinement-Python.ipynb) remplace les champs continus par des transports sur les arêtes d'un réseau. Les produits autour d'une plaquette donnent des observables invariantes de jauge, et les boucles de Wilson rendent la loi d'aire accessible au calcul. Le banc étudié est celui de U(1) compact. En dimension 2, une référence exacte contrôle la simulation : pour β = 0,6, la tension mesurée vaut 1,2499, contre 1,2474 pour la référence.

Cet accord étalonne le Monte Carlo. Il ne démontre ni le confinement d'une théorie non abélienne continue, ni la position d'une transition de phase. En dimension 4, le carnet observe un changement de comportement, sans le localiser.

### Géométrie euclidienne : lire une proposition d'unification comme une table de poids

[Jauge-05](Jauge/Jauge-05-Twisteurs-Euclidiens-Modele-Standard-Python.ipynb) part d'une sphère. Les structures complexes orthogonales de $\mathbb{R}^4$ qui sont auto-duales dans la convention du carnet forment un $S^2$, et chaque quaternion imaginaire unitaire en fournit une : orthogonale, de déterminant $+1$, de norme de Frobenius $2$. Le carnet mesure cette famille, la carte de Hopf qui la coordonne — dont la coordonnée perdue est une phase à droite —, puis la seconde composante de chiralité, que la carte explicite de la source fait apparaître avec un déterminant de $-1$. Il en tire les espaces propres qui portent les spineurs de Weyl, la conjugaison qui les échange, les poids de $\mathrm{U}(1)$ sur le fibré des spineurs, et la nécessité d'une demi-puissance : sans elle, la table des poids n'est pas symétrique, et un seul décalage entier la symétrise.

La proposition de la source se relit alors comme un calcul. Sur l'espace projectif $\mathbb{CP}^3$ des droites complexes de $\mathbb{C}^4$, une droite et son orthogonal portent les seize états d'une génération ; les cinq poids non nuls valent exactement $2$ fois l'hypercharge du modèle standard, à un écart mesuré nul. Un contre-témoin, où le poids de l'orthogonal vaut $-\tfrac12$ au lieu de $-\tfrac13$, donne un écart de $1{,}0$ : le contrôle sait échouer.

Ce calcul établit une coïncidence arithmétique, et rien de plus. Il n'établit ni la dynamique, que la source déclare rester à définir, ni l'origine des générations, qu'elle range parmi ses questions ouvertes. Le carnet sépare par écrit ce qu'il mesure, ce qu'il cite et ce qui reste ouvert.

### Les groupes de la physique : posés d'un côté, dérivés de l'autre

Jauge et Chaînes rencontrent les mêmes groupes par deux portes opposées. Jauge les pose, comme le fait un cours de physique, et vérifie les identités qu'ils entraînent. Chaînes rejoue une source qui prétend les dériver d'un axiome informationnel, et sépare ce qu'elle mesure de ce qu'elle cite.

- **Le double revêtement.** [Jauge-04](Jauge/Jauge-04-Points-Spineurs-Twisteurs-Python.ipynb) vérifie que SU(2) revient à l'opposé après un tour, $U(\theta + 2\pi) = -U(\theta)$. [Chaînes-10](Chaines/Chaines-10-Groupe-Rotations-Automorphismes-Directions-Python.ipynb) mesure le même phénomène en arithmétique exacte : un tour complet vaut $-I$ au bout qubit, pendant que son action sur les directions est l'identité.
- **La signature de l'espace-temps.** Jauge-04 lit la norme de Minkowski dans le déterminant d'une matrice hermitienne 2×2. [Chaînes-11](Chaines/Chaines-11-Groupe-Lorentz-Signature-Un-Contre-Trois-Python.ipynb) recalcule les crochets du groupe de Lorentz en fractions exactes, et trouve la signature un contre trois par deux méthodes de calcul.
- **Le groupe de jauge du modèle standard.** [Jauge-02](Jauge/Jauge-02-Invariance-Jauge-U1-SU2-Python.ipynb) construit l'invariance locale pour U(1) puis SU(2). [Chaînes-16](Chaines/Chaines-16-Invariance-Jauge-Groupe-Face-Python.ipynb) lit le groupe entier comme la tranche $S(U(2) \times U(3))$, mesure sa dimension par deux constructions qui s'accordent, et exhibe deux revêtements explicites de même noyau $\mathbb{Z}_6$.
- **L'hypercharge.** [Jauge-05](Jauge/Jauge-05-Twisteurs-Euclidiens-Modele-Standard-Python.ipynb) la retrouve dans les poids d'une génération, à un facteur 2 près et à écart nul. [Chaînes-01](Chaines/Chaines-01-Axiome-Intrication-Constante-Structure-Fine-Python.ipynb) la lit sur le lien de type $(2,3)$.

Dans les deux cas, un accord numérique n'établit que lui-même. Jauge-05 l'écrit pour une proposition d'unification ; Chaînes l'écrit pour chaque nom de la physique qu'elle rattache à un objet de la source.

### Intégrales : comparer les voies de calcul avant d'interpréter les nombres

[Intégrales-01](Integrales/Integrales-01-Triangle-Scalaire-Python.ipynb) construit le triangle scalaire et compare plusieurs voies de quadrature. Pour la famille isocèle, une expression en fonctions de Clausen fournit un contrôle supplémentaire, avec une valeur spéciale : J(1,1,2) = 2G, où G est la constante de Catalan. L'accord de plusieurs méthodes est utile, mais leur indépendance doit être examinée : les voies du carnet partagent la même paramétrisation.

Le [sunrise](Integrales/Integrales-02-Sunrise-Masses-Egales-Python.ipynb) partage l'ancrage I(0) = J(1,1,1) ≈ 2,343907. Faire varier le moment révèle une structure supplémentaire. [Intégrales-04](Integrales/Integrales-04-Sunrise-Courbe-Elliptique-Python.ipynb) fait apparaître une courbe elliptique, mesure ses périodes et les compare à des intégrales elliptiques complètes. Le rapport des périodes varie avec le moment : une valeur spéciale ne décrit pas toute la famille.

La [bulle](Integrales/Integrales-03-Bulle-Premiere-Divergence-Python.ipynb) ouvre une autre difficulté : l'intégrale diverge dans l'ultraviolet. On sépare le terme divergent, la partie finie et la dépendance à l'échelle de soustraction. Dans la convention du carnet, le coefficient du logarithme et la constante finie valent π². Changer de prescription modifie la partie finie : annoncer le nombre sans la convention lui ferait perdre son sens.

Les contre-tests instruisent autant que les accords. Le carnet sur la bulle distingue un artefact de quadrature d'un véritable terme qui décroît avec la coupure. Celui sur le sunrise teste puis refuse deux hypothèses de forme fermée, et attrape un facteur 2 dans une représentation hyperbolique. Les exercices invitent à modifier un paramètre, à anticiper une limite et à confronter plusieurs représentations du même objet.

### Intrication : un mot, deux objets, un témoin

Trois sous-séries emploient le mot « intrication ». [InfoQuant-01](InformationQuantique/InfoQuant-01-Intrication-Werner-PPT-Distillation-Python.ipynb) lui donne son sens habituel : un état composé qui ne s'écrit pas comme un mélange de produits. [Chaînes-01](Chaines/Chaines-01-Axiome-Intrication-Constante-Structure-Fine-Python.ipynb) l'emploie pour la structure d'une paire dans un axiome combinatoire. InfoQuant-01 commence par un tableau qui sépare les deux emplois. [Constructeur-01](Constructeur/Constructeur-01-Lois-Comme-Taches-Python.ipynb), enfin, se sert d'une mesure d'intrication comme d'un témoin : la négativité vaut 0,5 quand le médiateur est quantique, et zéro quand il est classique. C'est un exemple calculable de non-classicité, pas une expérience de gravité.

Une même frontière traverse ces carnets. InfoQuant-01 cite le théorème selon lequel la transposée partielle décide de l'intrication en dimensions 2×2 et 2×3, et seulement là : au-delà, des états intriqués passent le test. Constructeur-01 reste en 2×2, où une négativité nulle est donc un verdict. Chaînes-01 cite, pour fixer son « plafond de lisibilité » $d_1 d_2 \le 6$, les théorèmes sur les applications positives qui fondent cette même frontière ; ce plafond ne laisse lisibles que les types $(2,2)$ et $(2,3)$, et c'est sur le second que la charge s'écrit $Q = 6iY$. Le carnet [InfoQuant-02](InformationQuantique/InfoQuant-02-Trois-Copies-Werner-Distillabilite-Python.ipynb) se place de l'autre côté, là où le critère ne suffit plus et où la distillabilité reste une question ouverte.

### Jumeaux C# et Rust : une seconde implémentation comme contrôle

Les jumeaux n'utilisent que la bibliothèque de base de leur langage : aucun paquet NuGet, aucun crate. Ils ne peuvent donc pas déléguer le calcul à sympy, numpy ou mpmath, et doivent écrire eux-mêmes ce qu'ils vérifient. Ce choix change la nature du contrôle, dans un sens ou dans l'autre.

- **L'arithmétique devient exacte.** Le jumeau de [Jauge-02](Jauge/Jauge-02-Invariance-Jauge-U1-SU2-CSharp.ipynb) travaille en rationnels sur `BigInteger` : l'écart d'invariance n'est plus un petit nombre flottant, il vaut zéro. Celui de [Jauge-01](Jauge/Jauge-01-Theoreme-Noether-CSharp.ipynb) écrit son algèbre de polynômes sur des rationnels exacts.
- **La précision baisse.** Les jumeaux d'[Intégrales](Integrales/README.md) se passent de précision arbitraire. Ils travaillent en entiers à échelle fixe ou en double précision, et déclarent ce que cette précision leur permet encore d'affirmer : le jumeau de la bulle écrit par exemple qu'un test en double ne mesure pas l'écart de l'ordre de $10^{-29}$ que le carnet Python obtient sur la constante finie.
- **Le verdict est doublé d'une assertion.** Le jumeau de [Numérique-01](Numerique/Numerique-01-Burgers-Volumes-Finis-CSharp.ipynb) s'arrête si une valeur s'écarte du carnet Python. Celui de [Jauge-03](Jauge/Jauge-03-Action-Wilson-Confinement-CSharp.ipynb) se termine par une attestation de parité, valeur par valeur, alors que son générateur aléatoire n'est pas celui de numpy.
- **Les mêmes nombres par trois chemins.** [Constructeur-01](Constructeur/README.md) existe en Python, en C# et en Rust ; les deux jumeaux calculent leurs valeurs propres à la main et rendent les mêmes négativités.

Un jumeau ne prouve rien de plus que son carnet Python. Il établit que deux implémentations sans code commun rendent le même verdict, et il localise ce qui dépend de l'arithmétique choisie.

### Preuve et code : ce qu'un énoncé formel couvre

Numérique-02 et Jauge-03 rencontrent chacun un énoncé prouvé en Lean, et disent ce que la preuve ne couvre pas. [Numérique-02](Numerique/Numerique-02-Maxwell-Relativiste-Volumes-Finis-C-Python.ipynb) compile du C dont le dépôt amont prouve les équations : aucune déclaration ne rattache les théorèmes au code compilé, et c'est donc le carnet qui mesure la conservation et l'ordre. La section 8 de [Jauge-03](Jauge/Jauge-03-Action-Wilson-Confinement-Python.ipynb) présente un énoncé formel d'existence pour Yang–Mills en dimension 4, en recalcule la partie calculable et rappelle ce que la source laisse hors périmètre : ce n'est pas le problème de l'écart de masse.

### Lire une source de fondements : le cas de Chaînes

[Chaînes-01](Chaines/Chaines-01-Axiome-Intrication-Constante-Structure-Fine-Python.ipynb) rejoue une énumération et examine la valeur candidate obtenue pour la constante de structure fine. Retrouver le calcul de la source contrôle son exécution. Cela ne valide ni l'axiome de départ, ni les conjectures qui relient les objets combinatoires aux particules. Les carnets suivants gardent la même réserve : un nom de la mécanique quantique rattaché à un objet de la source reste un théorème conditionnel, et les prémisses ouvertes sont listées une à une.

### Activités transversales

| Travail proposé | Carnets d'appui | Question à traiter dans le compte rendu |
|---|---|---|
| Rompre une hypothèse | Jauge-01 : isotropie puis anisotropie. | Quelle conservation disparaît, et quel contrôle permet de l'observer ? |
| Raffiner une discrétisation | Numérique-01 : maillage et flux de Burgers. | L'erreur diminue-t-elle comme attendu, et quelle propriété reste à démontrer ? |
| Construire une référence indépendante | Intégrales-01 et 02 : quadrature, valeur spéciale et limite. | Les deux calculs pourraient-ils partager la même erreur de normalisation ? |
| Séparer signal et artefact | Intégrales-03 : coupure et quadrature. | Comment distinguer une erreur numérique d'un terme physique ou d'une convention ? |
| Délimiter une conclusion | Constructeur-01 ou Chaînes-01. | Qu'est-ce qui est calculé ici, supposé par le modèle ou seulement repris d'une source ? |
| Mesurer ce qu'une preuve ne couvre pas | Numérique-02. | Quelle déclaration relierait les théorèmes au code, et que mesure-t-on en son absence ? |
| Mettre une prédiction à l'épreuve | Numérique-01 puis le palier 01b. | Quelle prédiction le premier carnet autorisait-il, et quelle mesure la réfute ? |
| Comparer deux implémentations | Jauge-02 ou Intégrales-04 et leur jumeau C#. | Qu'est-ce qui change quand l'arithmétique devient exacte, ou quand elle passe en double précision ? |
| Retrouver un groupe par deux portes | Jauge-04 et Chaînes-10, ou Jauge-02 et Chaînes-16. | Le groupe est-il posé ou dérivé, et quel calcul le carnet rejoue-t-il lui-même ? |

Les exercices des carnets servent de point de départ à ces comparaisons. Conserver les hypothèses, les paramètres, les références et les sorties dans le compte rendu permet à un autre lecteur de comprendre ce qui a été testé.

### Comment contrôler un résultat lorsque la solution exacte manque ?

En [théorie de jauge](Jauge/README.md), partez de la quantité conservée associée à une symétrie chez [Noether](Jauge/Jauge-01-Theoreme-Noether-Python.ipynb). Avec [la jauge locale](Jauge/Jauge-02-Invariance-Jauge-U1-SU2-Python.ipynb), ce sont les descriptions en des points différents qu’il faut comparer. [L’action de Wilson](Jauge/Jauge-03-Action-Wilson-Confinement-Python.ipynb) donne ensuite une formulation sur réseau. Le [prolongement sur la transition U(1)](Jauge/Jauge-03b-Transition-U1-Compact-Python.ipynb) invite à examiner ce que la taille du réseau autorise à conclure.

Dans les [intégrales de Feynman](Integrales/README.md), comparez les deux chemins de calcul du [triangle scalaire](Integrales/Integrales-01-Triangle-Scalaire-Python.ipynb) avant d’aborder les [périodes elliptiques](Integrales/Integrales-04-Sunrise-Courbe-Elliptique-Python.ipynb). Deux quadratures qui partent de la même paramétrisation peuvent s’accorder et partager la même erreur de départ. Cherchez donc quelle hypothèse un calcul de contrôle met réellement à l’épreuve.

La même vigilance porte sur la portée d’un critère. Dans [l’étude des états de Werner](InformationQuantique/InfoQuant-01-Intrication-Werner-PPT-Distillation-Python.ipynb), la positivité de la transposée partielle caractérise la séparabilité en dimensions 2 × 2 et 2 × 3. En dimension supérieure, sa positivité seule ne suffit plus en général. Cette habitude de préciser le domaine d’un énoncé prépare à examiner les hypothèses des parcours [Constructeur](Constructeur/README.md) et [Chaînes](Chaines/README.md).

## Installation — pratique, tous niveaux

Aucun carnet ne demande de GPU, et tous sont livrés avec leurs sorties. Les carnets Python tournent sur le noyau `python3`, y compris Numérique-02, qui pilote depuis Python la compilation d'un fichier C. NumPy et Matplotlib suffisent pour Numérique-01. Les autres branches ajoutent SciPy, SymPy, mpmath ou pandas. Plusieurs carnets de Chaînes n'utilisent que la bibliothèque standard.

Depuis la racine du dépôt :

```bash
python -m venv .venv-physique   # python3 si la commande python n'existe pas
source .venv-physique/bin/activate
python -m pip install jupyterlab ipykernel numpy scipy sympy matplotlib mpmath pandas
python -m ipykernel install --user --name coursia-physique --display-name "Python — Physique"
jupyter lab MyIA.AI.Notebooks/SciencesCalcul/Physique/Numerique/Numerique-01-Burgers-Volumes-Finis-Python.ipynb
```

Sous Windows, activer l'environnement avec `.\.venv-physique\Scripts\Activate.ps1`. Sélectionner le noyau « Python — Physique », puis exécuter les cellules dans l'ordre. Les [commandes communes](../../../docs/reference/common-commands.md) complètent l'aide à l'environnement.

Certains carnets demandent davantage :

- **Jauge-04** utilise PyTorch : `python -m pip install torch`. Aucun GPU n'est requis.
- **PhysiqueML** utilise aussi PyTorch pour ses réseaux ; les carnets 10 et 11 ajoutent PyMC et ArviZ, et le carnet 13 ajoute DeepXDE : `python -m pip install torch pymc arviz deepxde`. Aucun GPU n'est requis.
- **Numérique-02** demande un compilateur C (`cc`, `gcc` ou `clang`, ou `gcc` dans WSL sur un poste Windows) et un accès réseau pour télécharger le fichier amont. Sans compilateur, il s'arrête sur une erreur explicite.

Les jumeaux C# tournent sur le noyau `.net-csharp` (.NET Interactive) et les jumeaux Rust sur le noyau `rust` (evcxr). Ni les uns ni les autres ne chargent de dépendance externe :

```bash
# Jumeaux C#
dotnet tool install --global Microsoft.dotnet-interactive
dotnet interactive jupyter install

# Jumeaux Rust
rustup component add rust-src
cargo install --locked evcxr_jupyter --version 0.22.0
evcxr_jupyter --install
```

Les calculs de haute précision et les simulations Monte Carlo demandent plus de temps que les exemples symboliques. Pour reproduire une expérience, conserver la précision numérique, les graines, les paramètres du réseau ou du maillage. Les références analytiques doivent être retrouvées à la tolérance du protocole ; les sorties stochastiques ne sont pas promises identiques bit à bit.

## Pour aller plus loin — Recherche

### Du contrôle numérique à la preuve

Une égalité simplifiée par SymPy, une borne démontrée dans le texte et une erreur mesurée sur quelques maillages n'ont pas la même portée. On peut approfondir chaque carnet en dressant la liste des hypothèses, des étapes démontrées et des propriétés seulement testées. Le raffinement du maillage, la variation de précision et les contre-exemples peuvent réfuter une implémentation ou révéler un oubli ; ils ne remplacent pas une preuve générale de convergence. Numérique-01 nomme trois questions ouvertes sur la preuve de correction d'un schéma, et [un document de méthode](../../../docs/reference/gorard-lanyonai-etape3.md) précise ce que les preuves du dépôt amont de Numérique-02 établissent.

Les références des sous-séries conduisent à Noether et aux théories de jauge, aux méthodes de volumes finis, aux intégrales de Feynman et à leurs fonctions spéciales. Dans Intégrales, la structure elliptique ouvre vers les méthodes analytiques du sunrise ; dans Jauge, le passage du réseau au continu demande de traiter séparément les limites de volume, de pas et d'échantillonnage, et la proposition d'unification euclidienne de twisteurs que distille Jauge-05 conduit à ses propres problèmes ouverts.

### Formalisations Lean

Aucun carnet de cette famille ne tourne sous un noyau Lean, jumeaux compris ; la seule formalisation en Lean de la famille est le lac compagnon `Physique/Chaines/chaines_lean/`, qui énonce et énumère les chaînes en Lean avec son jumeau anglais (`Chaines.Enumeration` et `Chaines.Enumeration_en`, convention i18n #4980) — il n'a pas encore de README et n'est pas cité ici ni dans [Chaines](Chaines/README.md). Les autres énoncés formels vivent ailleurs dans le dépôt. La violation d'une inégalité de Bell est le témoin opérationnel de l'intrication : sa borne quantique, celle de Tsirelson, est prouvée dans [Lean-13b](../../SymbolicAI/Lean/Lean-13b-CHSH-Tsirelson-Lean.ipynb), et sa saturation dans [Lean-13c](../../SymbolicAI/Lean/Lean-13c-CHSH-Landau-Saturation-Lean.ipynb). Les polynômes de Jones que Jauge-03 tire d'une R-matrice sont recalculés par une voie indépendante dans [KNOTS-02](../Mathematiques/Noeuds/KNOTS-02-Invariants-Python.ipynb). L'énoncé d'existence Yang–Mills cité par Jauge-03 a sa cartographie sourcée, liée depuis la section « Autour de 03 » de [Jauge](Jauge/README.md), qui dit ce qui y est prouvé et ce qui reste hors périmètre.

### Fonctions de Green et probabilités

Le carnet [Marches — retour de Pólya et intégrales de Watson](../../Probas/Applications/Marches/Marches-01-Retour-Polya-Watson-Python.ipynb), dans la sous-série [Marches de Probas/Applications](../../Probas/Applications/Marches/README.md), offre un pont précis vers les fonctions de Green des marches sur réseau. Comparer les objets, leurs singularités et leurs représentations aide à reconnaître une structure mathématique commune sans confondre les modèles physiques et probabilistes.

### Géométrie et rendu

La relation d'incidence de Jauge-04 décrit des rayons de lumière. La série [GenAI/3D](../../GenAI/3D/README.md) étudie des représentations de scènes où la même géométrie sert au rendu.

### Lire les propositions de fondements avec leurs hypothèses

[Constructeur](Constructeur/README.md) et [Chaînes](Chaines/README.md) permettent un travail de lecture critique : reconstruire une implication, identifier ses hypothèses et chercher un contre-témoin. Les bibliographies locales distinguent les textes fondateurs, les résultats repris et les questions encore ouvertes. Un accord avec une constante connue s'examine avec la construction qui l'a produit et les choix qu'elle laisse libres.

## Ressources — tous niveaux

- [Numérique](Numerique/README.md) : équations de conservation, problème de Riemann, schémas d'ordre un et deux, et exercices.
- [Jauge](Jauge/README.md) : Noether, symétries locales, calcul sur réseau, spineurs, twisteurs et structures complexes.
- [Intégrales](Integrales/README.md) : intégrales à boucles, fonctions spéciales et bibliographie des objets étudiés.
- [Information quantique](InformationQuantique/README.md) : états mixtes, intrication, témoins et canaux, calculés sur des matrices.
- [Constructeur](Constructeur/README.md) : textes sur les tâches possibles et impossibles en physique.
- [Chaînes](Chaines/README.md) : source étudiée, reproduction et statut des propositions.
- [PhysiqueML](PhysiqueML/README.md) : révision mathématique, cartographie des méthodes apprises et comparaison aux socles existants.

[Retour aux notebooks](../../README.md) · [Catalogue du dépôt](../../../COURSE_CATALOG.generated.md) · [Licence](../../../LICENSE)
