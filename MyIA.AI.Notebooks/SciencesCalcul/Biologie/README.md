---
pagetitle: "Bio & Médecine — les mathématiques et les algorithmes du vivant"
---

# Biologie — Du repliement des molécules à la propagation des épidémies

[↑ Sciences et calcul](../README.md) · [Parcours de notebooks](../../README.md) · [Catalogue](../../../COURSE_CATALOG.generated.md)

Comment une protéine se replie-t-elle ? Combien de personnes une épidémie touchera-t-elle ? À partir de quelle intensité un courant déclenche-t-il une impulsion nerveuse ? Dans cette série, vous construisez un modèle du phénomène, puis vous cherchez comment vérifier la réponse qu’il donne.

Prenez [le neurone du premier carnet](Neurones/Neurones-01-Le-Neurone-Python.ipynb). Au terme de la simulation, le détecteur n’a enregistré aucune impulsion. Le courant est-il trop faible ? Avant de l’augmenter, regardez combien de temps le programme a laissé au neurone pour réagir. L’observation dure 400 millisecondes. Si on la prolonge en gardant le même courant, le signal franchit le seuil de détection à **734,34 millisecondes**.

Le premier calcul répondait exactement à la question « Y a-t-il eu une décharge pendant ces 400 millisecondes ? » On allait pourtant en tirer une conclusion sur l’intensité du courant. Dans chaque sous-série, une expérience de ce genre aide à distinguer ce que le calcul établit de ce qu’on aimerait en déduire sur le vivant.

## Comment lire ce README — Découverte

Ce parcours s’adresse aux étudiants en biologie, médecine, mathématiques appliquées et informatique scientifique, ainsi qu’aux enseignants qui cherchent des travaux pratiques sur des données à vérité connue. [Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture).

- **Pour découvrir**, commencez par [le repliement des protéines](#repliement-des-protéines-et-de-larn). Une hélice et son image dans un miroir suffisent pour comprendre une limite du modèle. Les sorties enregistrées se lisent sans installation.
- **Pour un cours de licence**, choisissez une question dans le [parcours principal](#parcours-principal--du-modèle-au-contrôle). Avec Python et les bases du calcul différentiel, vous pouvez commencer par [les populations et les épidémies](Dynamiques/README.md). Pour un premier projet d’algorithmique, essayez [l’alignement de séquences](Sequences/README.md).
- **Pour un projet de master**, partez d’un résultat qui vous surprend. Cherchez une seconde façon de l’obtenir, puis un cas où les deux calculs devraient diverger. La [couverture de Markov](#information-échangée-entre-régions-du-cerveau) donne un exemple sur une loi de probabilité connue.

Les sous-séries sont indépendantes. Les numéros indiquent l’ordre des expériences à l’intérieur de chacune. Les guides locaux donnent la liste des carnets et les exercices.

## Parcours principal — Du modèle au contrôle

| Question | Sous-série et premier carnet | Ce qu'on y apprend | Public et prérequis | Pour approfondir |
|---|---|---|---|---|
| Comment une molécule se replie-t-elle ? | [Structures](Structures/README.md) · [Liaisons hydrogène et squelette protéique](Structures/Structures-01-Liaisons-Hydrogene-Squelette-Proteique-Python.ipynb) | Construire une hélice, comparer les plis d’une protéine sur un réseau carré et compter les appariements possibles d’un ARN circulaire. | Licence avancée, géométrie dans l’espace, graphes et optimisation combinatoire | [Du sens de l’hélice au choix du pli](#repliement-des-protéines-et-de-larn) |
| Comment une population ou une épidémie évolue-t-elle ? | [Dynamiques](Dynamiques/README.md) · [Populations et épidémies](Dynamiques/Dynamiques-01-Populations-et-Epidemies-Python.ipynb) | Modéliser la croissance, les cycles entre proies et prédateurs et la contagion. Suivre la transmission des gènes d’une génération à l’autre. | Licence, Python et équations différentielles | [Épidémies sur réseau et génétique de Mendel](#populations-épidémies-et-transmission-des-gènes) |
| Comment comparer deux séquences d’ADN ou de protéines ? | [Séquences](Sequences/README.md) · [Alignement par programmation dynamique](Sequences/Sequences-01-Alignement-Programmation-Dynamique-Python.ipynb) | Aligner des séquences entières ou des fragments, retrouver des sites homologues et rechercher un motif dans l’ADN. | Licence, algorithmique et probabilités | [Du score d’alignement à la détection d’un motif](#alignement-de-séquences-et-recherche-de-motifs) |
| Comment distinguer les effets de la sélection de ceux du hasard ? | [Évolution](Evolution/README.md) · [Théorie de l’assemblage](Evolution/Evolution-01-Theorie-Assemblage-Python.ipynb) | Mesurer le coût de construction d’un objet, expliquer le nombre de ses copies sous un modèle neutre et simuler l’effet de la recombinaison génétique. | Licence à licence avancée, combinatoire, probabilités et génétique des populations | [Assemblage et avantage de la reproduction sexuée](#évolution-sélection-et-recombinaison-génétique) |
| Comment un neurone émet-il un potentiel d’action ? | [Neurones](Neurones/README.md) · [Le neurone](Neurones/Neurones-01-Le-Neurone-Python.ipynb) | Suivre une impulsion, étudier l’activité d’une population de neurones et mesurer la complexité d’un signal cérébral simulé. | Licence avancée à master, systèmes dynamiques et probabilités | [De l’impulsion à l’activité collective](#du-potentiel-daction-aux-signaux-cérébraux) |

## Méthode — Cinq questions pour les travaux pratiques

Gardez une page de notes en cinq parties. Elles reprennent le [contrat des cinq points du hub](../README.md#méthode--le-contrat-des-cinq-points).

1. **Modèle.** Quelle hypothèse rend le problème calculable ? Que laisse-t-elle de côté ?
2. **Calcul.** Écrivez les étapes de l’algorithme. Quelle grandeur sort du programme ? Précisez l’unité, le domaine exploré et, pour une simulation, la durée de l’observation.
3. **Contrôle indépendant.** Que prédit une solution analytique, un invariant, une bibliothèque de référence ou un résultat publié qui ne partage pas le code du calcul ?
4. **Contre-témoin.** Quel changement devrait faire échouer le contrôle ? S’il réussit encore, examinez ce qui lui échappe.
5. **Statut.** Séparez ce que les sorties permettent de mesurer, ce que les sources citées établissent et la question encore ouverte.

## Approfondissements — Licence et master

### Repliement des protéines et de l’ARN

Une protéine est une chaîne d’acides aminés. Comment passe-t-on de leur ordre le long de la chaîne à une forme dans l’espace ? [Structures](Structures/README.md) commence par un petit morceau de protéine qui s’enroule en hélice. On étudie ensuite les plis d’une chaîne entière sur un quadrillage. Avec l’ARN, la question change encore. Quelles bases éloignées le long du brin peuvent se retrouver face à face ?

#### Le test du miroir

Imaginez une hélice qui tourne vers la droite. Son image tourne vers la gauche. En passant de l’une à l’autre, vous avez conservé les distances entre les points et les angles non orientés. Un critère de liaison hydrogène qui s’appuie sur ces seules mesures saura-t-il choisir ?

Le [premier carnet](Structures/Structures-01-Liaisons-Hydrogene-Squelette-Proteique-Python.ipynb) construit le squelette peptidique en répétant le même couple d’angles dièdres $(\varphi,\psi)$ à chaque résidu. Une rotation et une translation le long d’un même axe font passer d’un résidu au suivant. On peut ainsi comparer ce mouvement de vis à sa formule analytique, puis faire varier les deux angles pour dresser une carte des hélices.

L’hélice α satisfait les quatre conditions géométriques retenues pour la liaison hydrogène. Est-elle seule ? Sur les 5 184 cases de la carte, les distances en retiennent 178. Les conditions angulaires en éliminent 24. Les 154 restantes couvrent une famille de 3,5099 à 4,1289 résidus par tour et se répartissent en **deux régions de 77 cases**, images l’une de l’autre. Une torsion signée change de signe dans le miroir. Le critère employé, lui, est achiral. Et comme les distances ne sont bornées que vers le haut, il peut même accepter deux atomes trop proches.

#### Quels plis rapprochent les résidus hydrophobes ?

Sur le [réseau carré du deuxième carnet](Structures/Structures-02-Repliement-Reseau-Energie-Isoperimetrie-Python.ipynb), chaque résidu occupe une case distincte. Chaque fois que deux résidus hydrophobes (H) sont voisins sur la grille sans se suivre sur la chaîne, leur contact abaisse l’énergie d’une unité. Les résidus polaires (P) occupent de la place et n’apportent aucun gain de ce type.

En fixant le premier pas vers l’est, le programme énumère 4 067 conformations à dix résidus et 30 073 à douze. Pour contrôler le dénombrement, un second algorithme laisse le premier pas libre. De trois à huit résidus, il retrouve exactement quatre fois l’effectif précédent, une fois pour chaque direction de départ.

Le contour des cases hydrophobes fournit une première borne sur le nombre de contacts. Coloriez ensuite la grille en damier. Chaque pas change de couleur, si bien qu’un contact ne peut unir que des positions de parités opposées. Cette seconde borne complète la première. Les deux sont vérifiées sur les 1 024 séquences de longueur dix.

Pour la chaîne `HHPHPPHPPH`, une recherche qui s’arrête dès qu’aucun déplacement ne fait baisser l’énergie peut se laisser prendre à **90 pièges**. Sur les 92 minima locaux stricts, seules deux conformations atteignent l’énergie minimale de −4. Elles sont images l’une de l’autre dans un miroir et comptent ici pour un seul pli.

Une marche aléatoire peut quitter un tel minimum en acceptant de remonter en énergie. À quels plis reviendra-t-elle le plus souvent ? Même si vous égalisez toutes les énergies et tirez au sort uniformément parmi les voisins, la fréquence de visite à long terme reste proportionnelle au nombre de voisins sur le graphe connexe étudié. Quand on rétablit la préférence pour les basses énergies, le voisinage intervient encore. La loi stationnaire calculée s’écarte de la loi de Gibbs de 0,2256 en variation totale. La [version C#](Structures/Structures-02-Repliement-Reseau-Energie-Isoperimetrie-CSharp.ipynb) permet de confronter les dénombrements exacts avant de comparer les tirages.

#### Un ARN circulaire peut-il avoir plusieurs repliements optimaux ?

Certains ARN, comme ceux des viroïdes, forment un cercle. Pour représenter [l’ARN du troisième carnet](Structures/Structures-03-ARN-Circulaire-Repliement-Paires-Python.ipynb), inscrivez les bases sur un cercle et tracez une corde pour chaque paire. Les cordes ne se croisent pas et chaque base sert au plus une fois. Le modèle exige au moins trois positions entre les deux bases d’une paire sur chacun des deux arcs. Même la paire qui enjambe le début de votre liste doit respecter cette règle.

On adapte la récurrence de Nussinov pour maximiser le nombre de paires, puis on contrôle le calcul par énumération exhaustive sur les petits cas et par programmation linéaire en nombres entiers. Tourner la feuille change la première base de la liste sans changer le maximum. Il reste à compter les dessins qui l’atteignent. **À neuf bases, sur les 512 séquences formées de A et de U, 510 admettent au moins une paire. Aucune de ces 510 n’a de repliement optimal unique** avec les règles du carnet.

Comment le classement changerait-il si l’on minimisait une énergie au lieu de compter les paires ? C’est un prolongement possible, tout comme l’apprentissage sur des graphes de protéines. Les séries [Search](../../Search/README.md) et [SymbolicAI](../../SymbolicAI/README.md) permettent d’explorer d’autres formulations des contraintes.

### Populations, épidémies et transmission des gènes

Combien d’individus une population comptera-t-elle demain ? La croissance logistique offre un premier étalon. Sa solution explicite permet de mesurer l’erreur numérique. Dans [Dynamiques](Dynamiques/README.md), quand le pas de la méthode d’Euler passe de 0,5 à 0,25, l’erreur maximale passe de 6,12 à 3,10. On retrouve presque la division par deux attendue pour une méthode d’ordre un.

Pour les proies et les prédateurs du modèle de Lotka-Volterra, le carnet change de contrôle. Une expression calculée à partir des deux effectifs, l’intégrale première, doit garder sa valeur initiale. Avec un pas de 0,1, les deux populations restent positives et pourtant l’écart maximal atteint environ **quinze fois la valeur initiale** de cet invariant. Avec un pas de 0,5, le calcul donnerait même un effectif négatif au 31ᵉ pas. La [version C#](Dynamiques/Dynamiques-01-Populations-et-Epidemies-CSharp.ipynb) permet de suivre le choix d’un pas adaptatif.

Combien de personnes auront contracté l’infection quand l’épidémie s’arrêtera ? Le modèle SIR suit les personnes susceptibles d’être infectées, celles qui sont infectieuses et celles qui sont retirées de la chaîne de transmission. À partir du nombre de reproduction de base $R_0$ et des conditions initiales, on peut résoudre l’équation de la taille finale par dichotomie. Le carnet compare cette prédiction au cumul obtenu en simulant l’épidémie jour après jour.

Sur un [réseau de contacts](Dynamiques/Dynamiques-02-Epidemies-sur-Reseau-Python.ipynb), une file d’événements ordonne les contaminations et les guérisons. La percolation statique offre un second calcul, en tirant au sort les liens qui transmettent l’infection. Les moyennes sont proches dans un premier essai. L’écart se creuse quand une même date de guérison limite toutes les transmissions issues d’une personne. Sur un anneau, la formule de seuil fondée sur les seuls nombres de voisins est elle-même mise en défaut. La [simulation en C#](Dynamiques/Dynamiques-02-Epidemies-sur-Reseau-CSharp.ipynb) retrouve ce contraste avec d’autres tirages.

#### Comment les gènes se transmettent-ils à la génération suivante ?

Dans [Mendel et les cartes géniques de Sturtevant](Dynamiques/Dynamiques-03-Mendel-Sturtevant-Cartes-Geniques-Python.ipynb), l’unité de temps devient la génération. Pour obtenir les fréquences des génotypes de la descendance, on multiplie deux formes linéaires, une par parent, puis on retrouve le résultat en énumérant les croisements. La formule de Hardy-Weinberg donne une distribution que ce calcul reproduit à l’identique. C’est un point fixe, comme la loi stationnaire de la marche sur le quadrillage.

Quand plusieurs gènes sont en jeu, on suit l’entropie au cours des recombinaisons pour étudier l’équilibre de Robbins-Geiringer. Si deux positions ne se séparent jamais, elles restent liées. Au quarantième tour, le calcul en fractions donne encore une distance de 0,5 à l’équilibre complet, alors que la distance à l’équilibre par blocs approche zéro. Peut-on, à l’inverse, retrouver l’ordre des gènes à partir de la fréquence de leurs séparations ? C’est le problème de cartographie qui clôt le carnet.

### Alignement de séquences et recherche de motifs

Pour comparer deux protéines, écrivez leurs séquences d’acides aminés sur les bords d’une grille et dessinez un chemin. Les pas diagonaux mettent deux lettres en regard. Les autres laissent une place vide. L’alignement global tient compte des deux séquences entières, l’alignement local en retient les fragments qui se correspondent le mieux. Une pénalité affine distingue l’ouverture d’une brèche de son prolongement.

Sur des mots très courts, il est encore possible d’énumérer les chemins pour contrôler la programmation dynamique. Dans [Séquences](Sequences/README.md), les 900 paires de l’essai global donnent 127 180 alignements possibles. L’écart maximal entre les scores optimaux des deux calculs vaut zéro. Une règle qui choisit à chaque pas le gain immédiat le plus élevé manque l’optimum sur 97 des 100 paires de son propre essai.

Sur des protéines publiques, Biopython retrouve les mêmes scores pour les deux insulines en alignement global et les deux globines en alignement local. Une erreur volontaire dans la récurrence est repérée à la fois par l’énumération sur les mots courts et par Biopython sur les insulines.

**Le meilleur alignement retrouve-t-il les sites issus d’un même ancêtre ?** Le carnet construit une matrice de substitution à partir d’un modèle de mutation et vérifie le score moyen à l’aide de l’information mutuelle. Sur des séquences simulées dont on connaît l’histoire, la part moyenne de sites homologues retrouvés passe de 0,996 à 0,592 quand le paramètre de distance passe de 0,1 à 0,9.

Dans le [deuxième carnet](Sequences/Sequences-02-Recherche-Motif-Poids-Positionnel-Python.ipynb), une matrice de poids positionnelle indique quelles lettres sont attendues à chaque position d’un motif d’ADN. On fait glisser cette matrice sur des séquences dans lesquelles on a inséré le motif à des endroits connus. Le détecteur donne 89 réponses et en localise 88 correctement, à deux positions près. Présenté à deux publics, le même bilan peut prendre deux formes.

| Question | Calcul | Lecture |
|---|---:|---|
| Quand le détecteur répond, quelle proportion de ses réponses est bien localisée ? | 88 / 89 | **98,9 % de précision** |
| Parmi les emplacements connus, quelle proportion retrouve-t-il ? | 88 / 200 | **44 % de rappel** |

La première ligne aide à décider quelle confiance accorder à une réponse. La seconde indique ce qu’on risque de manquer. En passant à la [version C#](Sequences/Sequences-02-Recherche-Motif-Poids-Positionnel-CSharp.ipynb), comparez d’abord les scores obtenus sur les mêmes exemples, puis examinez le rôle des tirages dans le choix du seuil.

### Évolution, sélection et recombinaison génétique

La présence de nombreuses copies d’un objet complexe est-elle un indice de sélection ? Pour le savoir, il faut préciser ce qu’on appelle complexe, puis calculer combien de copies on attendrait par hasard. La théorie de l’assemblage mesure la complexité par **le nombre minimal de jonctions** nécessaires pour construire un objet à partir de pièces élémentaires réutilisables.

#### Combien de jonctions pour assembler une séquence ?

Voici deux façons de construire le mot `0111111` à partir des caractères `0` et `1`. Chaque jonction colle deux morceaux disponibles et laisse le résultat à disposition. Un même morceau peut servir deux fois.

| Construction | Première jonction | Deuxième | Troisième | Quatrième |
|---|---|---|---|---|
| Allonger la suite de `1` | `11` | `1111` | `111111` | `0111111` |
| Allonger le début du mot | `11` | `011` | `01111` | `0111111` |

Trois jonctions auraient-elles suffi ? La première donne un morceau de longueur deux. La deuxième permet d’atteindre quatre caractères au maximum. Pour atteindre sept au troisième coup, il faudrait donc avoir déjà construit un morceau de trois et un de quatre. Une seule des deux premières jonctions a pu fournir un morceau aussi long. **Le coût minimal est donc quatre**, quel que soit le chemin du tableau.

Le programme confronte ce calcul à deux autres solveurs sur les mots binaires de longueur au plus huit. Il établit aussi une borne constructive fondée sur la compression LZ78. Pour 1 024 lettres identiques, la borne vaut 88 alors que dix doublements suffisent.

Dans la dernière expérience du [carnet d’assemblage](Evolution/Evolution-01-Theorie-Assemblage-Python.ipynb), on conserve les morceaux intermédiaires. Chaque tour forme toutes les concaténations possibles à partir des morceaux disponibles au début du tour. Les résultats rejoignent le répertoire pour le tour suivant. On compte seulement les mots qui apparaissent pour la première fois au second tour. Les deux lignes donnent alors **553 et 961 mots nouveaux**. Les deux constructions ont le même coût, mais elles laissent des morceaux différents. C’est ce qui change la suite des possibilités. Attention à l’unité de compte. Deux tours peuvent mobiliser bien plus de deux jonctions individuelles.

#### Combien de copies le hasard suffit-il à expliquer ?

[Évolution](Evolution/README.md) pose ensuite la question du recensement. On calcule d’abord l’espérance de l’indice collectif d’assemblage sous un modèle neutre, sans sélection. Mais sur quels objets porte la somme ? Dans [l’expérience de tirage](Evolution/Evolution-02-Equation-Selection-Echelle-Python.ipynb), on observe 184 types distincts parmi 200 objets. Les 840 autres types du catalogue n’apparaissent jamais. Oublier de les exclure d’une somme définie sur les seuls présents suffit à en changer le signe.

Que change la reproduction sexuée ? Dans la [population finie du troisième carnet](Evolution/Evolution-03-Avantage-Sexe-Python.ipynb), les mutations sont irréversibles. En reproduction asexuée, une fois la classe de génomes la moins chargée en mutations disparue, la population ne peut plus la reconstituer. C’est l’effet de cliquet. La recombinaison peut réunir dans un même génome des versions intactes conservées chez des individus différents. La [variante C#](Evolution/Evolution-03-Avantage-Sexe-CSharp.ipynb) permet de comparer les fréquences observées avec d’autres tirages.

Le dernier carnet revient aux constituants d’une molécule. Dans [l’alphabet chimique pondéré](Evolution/Evolution-04-Alphabet-Chimique-Python.ipynb), renommer chaque symbole de façon réversible conserve le coût de construction. Additionner les poids, en revanche, fait perdre l’ordre des lettres.

### Du potentiel d’action aux signaux cérébraux

Revenez au [neurone de l’ouverture](Neurones/Neurones-01-Le-Neurone-Python.ipynb). Le carnet compare les courants ioniques de Hodgkin-Huxley, la réduction à deux variables de FitzHugh-Nagumo et le modèle à intégration et déclenchement avec fuite. Dans le modèle de FitzHugh-Nagumo, la première perte de stabilité de l’équilibre se situe vers 0,29666 en unités de courant du modèle. À 0,3, la trajectoire met encore plus de 700 millisecondes à franchir le seuil choisi. Le calcul de stabilité décrit le voisinage d’un équilibre. Le détecteur attend que la trajectoire atteigne un niveau fixé à l’avance.

Avec une [population disposée en anneau](Neurones/Neurones-02-Populations-et-Motifs-Python.ipynb), une zone reste active après l’arrêt du stimulus. Sur la figure déroulée, elle apparaît en haut et en bas de l’image. Rapprochez les deux bords pour retrouver une seule zone. Après 25 secondes, son amplitude vaut 1,248. Quand on mélange les connexions en conservant le nombre de voisins, elle tombe à 0,0119. Dans cet essai, la disposition des liens compte autant pour l’interprétation du graphique que pour celle du calcul.

Comment résumer une courbe entière ? Dans [Signaux et complexité](Neurones/Neurones-03-Signaux-et-Complexite-Python.ipynb), deux signaux synthétiques donnent le même nombre de facteurs de Lempel-Ziv par point après conversion en bits, à la précision affichée. En mesurant leur dimension fractale par la méthode de Higuchi à plusieurs échelles, on retrouve pourtant des dimensions différentes, 1,302 et 1,499, proches des valeurs de référence 1,3 et 1,5. Un estimateur indépendant fondé sur le spectre s’écarte à son tour de la référence sur le signal lisse et sur le bruit blanc. Les signaux simulés permettent de savoir où chaque mesure perd sa pertinence.

### Information échangée entre régions du cerveau

Quand on connaît l’activité d’une région du cerveau, que peut-on en déduire sur celle d’une autre région ? Et si l’on connaît déjà les états qui les relient, qu’apprend-on encore ? Dans [Information entre régions](Neurones/Neurones-04-Information-entre-Regions-Python.ipynb), on isole cette question sur des distributions construites. Les valeurs en bits qui suivent portent sur ces modèles. Deux bits indépendants et équilibrés permettent ensemble de dire s’ils diffèrent. Chacun pris isolément laisse la réponse entièrement incertaine. C’est un exemple de **synergie**.

La dernière étude du carnet introduit une **couverture de Markov**. Dans ce modèle, un état sensoriel et un état actif forment une frontière entre l’intérieur du système et l’extérieur à l’instant suivant. À lui seul, l’état intérieur renseigne sur cet extérieur futur à hauteur de 0,416 bit environ. Si l’on connaît déjà l’état sensoriel, l’information supplémentaire tombe à 0,062 bit. Si l’on connaît aussi l’état actif, elle s’annule à la précision du calcul.

Ajoutons une liaison directe de l’extérieur présent vers l’intérieur présent. Même en connaissant les deux états de la frontière, on retrouve alors une dépendance avec l’extérieur futur. Le carnet permet aussi d’observer ce que le hasard peut imiter. Sans liaison directe, la valeur exacte est nulle, mais l’estimation moyenne sur vingt échantillons de 2 000 tirages atteint 0,00127 bit. Ce chiffre dépend de l’estimateur et de la taille des échantillons. Quel écart accepteriez-vous avant de mettre en cause la frontière ?

## Installation — Pratique

Vous pouvez lire les résultats dans les carnets ou les reproduire sur CPU. Depuis la racine du dépôt, ces commandes préparent un noyau Python pour Dynamiques, Structures et Séquences dans un shell Bash.

```bash
python -m venv .venv-biomedecine   # python3 si la commande python n'existe pas
source .venv-biomedecine/bin/activate
python -m pip install jupyterlab ipykernel numpy scipy matplotlib biopython brian2 dit
python -m ipykernel install --user --name coursia-biomedecine --display-name "Python — Bio & Médecine"
python -m jupyter lab MyIA.AI.Notebooks/SciencesCalcul/Biologie
```

Sous PowerShell, remplacez la ligne d’activation par `.\.venv-biomedecine\Scripts\Activate.ps1`. Sélectionnez le noyau « Python — Bio & Médecine » et exécutez les cellules dans l’ordre. Pour les variantes C# de Dynamiques, Structures, Séquences et Évolution, choisissez `.net-csharp` après la [configuration de .NET Interactive](../../../docs/reference/kernels-runtime.md).

| Série | Dépendances et données à vérifier avant le calcul |
|---|---|
| [Structures](Structures/README.md) | NumPy, SciPy et Matplotlib. Le contrôle par programme entier du 03 demande une version de SciPy qui propose `scipy.optimize.milp`. |
| [Dynamiques](Dynamiques/README.md) | NumPy, SciPy et Matplotlib pour le 01. NumPy et la bibliothèque standard suffisent pour les 02 et 03. Le 02 gère la file d’événements avec `heapq`. |
| [Séquences](Sequences/README.md) | NumPy, Matplotlib et Biopython. Le dernier contrôle du 01 télécharge quatre séquences publiques. |
| [Évolution](Evolution/README.md) | Le 03 emploie NumPy et Matplotlib. Les 01, 02 et 04 font appel au module `ict.assembly_index`. Conservez l’arborescence du dépôt. |
| [Neurones](Neurones/README.md) | Vérifiez les versions de Python et de Brian2 pour le 01. Le 02 emploie SciPy, le 03 se contente de NumPy et Matplotlib et le 04 ajoute `dit` et les [modules partagés de la série ICT](../../IIT/ICT-Series/README.md). |

### Ouvrir directement une expérience

Choisissez une ligne à la place de la commande qui ouvre tout le dossier.

```bash
jupyter lab MyIA.AI.Notebooks/SciencesCalcul/Biologie/Dynamiques/Dynamiques-01-Populations-et-Epidemies-Python.ipynb
jupyter lab MyIA.AI.Notebooks/SciencesCalcul/Biologie/Dynamiques/Dynamiques-02-Epidemies-sur-Reseau-Python.ipynb
jupyter lab MyIA.AI.Notebooks/SciencesCalcul/Biologie/Dynamiques/Dynamiques-03-Mendel-Sturtevant-Cartes-Geniques-Python.ipynb
jupyter lab MyIA.AI.Notebooks/SciencesCalcul/Biologie/Structures/Structures-01-Liaisons-Hydrogene-Squelette-Proteique-Python.ipynb
jupyter lab MyIA.AI.Notebooks/SciencesCalcul/Biologie/Structures/Structures-02-Repliement-Reseau-Energie-Isoperimetrie-Python.ipynb
jupyter lab MyIA.AI.Notebooks/SciencesCalcul/Biologie/Structures/Structures-03-ARN-Circulaire-Repliement-Paires-Python.ipynb
jupyter lab MyIA.AI.Notebooks/SciencesCalcul/Biologie/Sequences/Sequences-01-Alignement-Programmation-Dynamique-Python.ipynb
```

## Pour aller plus loin — Recherche

- **Comment reconnaître deux modèles impossibles à départager avec la seule valeur finale ?** Les [méthodes numériques de Physique](../Physique/Numerique/README.md) aident à estimer l’erreur de calcul. [L’inférence probabiliste](../../Probas/Infer/README.md) et [PyMC](../../Probas/PyMC/README.md) permettent d’aborder l’incertitude sur les paramètres.
- **Que vaut un optimum quand plusieurs chemins l’atteignent ?** Comparez le [décodage de Viterbi](../../NLP/NLP-03-HMM-Viterbi-Python.ipynb) aux chemins de la grille de Séquences. Les séries [Recherche](../../Search/README.md) et [Intelligence artificielle symbolique](../../SymbolicAI/README.md) donnent d’autres moyens d’explorer ou de contraindre cet espace.
- **Quand une régularité collective peut-elle apparaître ?** Poursuivez le travail sur les populations avec [la dynamique des réplicateurs](../../GameTheory/Dynamics/README.md), celui sur les motifs avec [la morphogenèse](../../IIT/ICT-Series/ICT-06c-Turing1952-Thom-Morphogenese-Python.ipynb) et celui sur les échanges d’information avec [les conventions de signalisation](../../IIT/ICT-Series/ICT-26-SignalingConvention-Python.ipynb).

### Questions à explorer

Ces pistes situent les prolongements de la série. Les deux premières n’ont encore aucun dossier dédié ici.

| Question | Modèles et méthodes envisagés | Prérequis et prolongements |
|---|---|---|
| Comment un réseau de gènes produit-il un comportement ? | Relier la loi d’action de masse, les cinétiques de Michaelis-Menten et de Hill à un interrupteur bistable ou à un oscillateur, le répressilateur. Étudier l’apparition de motifs de Turing. | Licence avancée, cinétique chimique et équations différentielles. Comparer à la réaction-diffusion de Gray-Scott dans [ICT](../../IIT/ICT-Series/README.md). L’étude des réseaux pourrait faire appel à `networkx`. |
| Comment reconstruire une image médicale ou estimer une grandeur à partir de mesures indirectes ? | Étudier la transformée de Radon et la rétroprojection filtrée en tomographie, l’espace $k$ en IRM, puis la pharmacocinétique compartimentaire, les tests imparfaits et l’analyse de survie. | Master, algèbre linéaire, probabilités et statistique. [Inférence bayésienne](../../Probas/Infer/README.md) pour l’état caché et `scikit-survival` pour la survie. |
| Comment quantifier l’incertitude sur une épidémie ? | Comparer la simulation stochastique de Gillespie à l’équation déterministe et estimer les paramètres du modèle. | [PyMC](../../Probas/PyMC/README.md) pour l’inférence. |
| Comment rechercher un motif inconnu dans l’ADN ? | Inférer un motif implanté dans des séquences simulées, étudier les modèles de Markov cachés de profil et les heuristiques de recherche par graines. | [Inférence probabiliste](../../Probas/Infer/README.md) et [Viterbi](../../NLP/NLP-03-HMM-Viterbi-Python.ipynb). |
| Comment relier l’activité neuronale à sa localisation sur le cortex ? | Passer de l’anneau à des cartes corticales et comparer les équations de câble aux schémas numériques utilisés en physique. | [Physique numérique](../Physique/Numerique/README.md) pour les équations aux dérivées partielles. |

### Données et statut des résultats

Les simulations partent de paramètres connus pour que l’on puisse mesurer ce que la méthode retrouve. Une donnée réelle demande une provenance et une licence établies. Elle se charge à l’exécution et reste hors du dépôt. La série exclut les données de patients non publiques. Elle enseigne la modélisation du vivant et ne formule aucune recommandation clinique.

Pour ajouter une expérience, réutilisez le module du dépôt quand il existe et signalez toute réécriture pédagogique. Un carnet est livré après exécution complète, avec ses sorties réelles enregistrées dans le dépôt. Le catalogue généré tient les effectifs à jour.

## Ressources — Tous niveaux

[Commandes communes](../../../docs/reference/common-commands.md) · [Catalogue des carnets](../../../COURSE_CATALOG.generated.md) · [Licence](../../../LICENSE) · [Retour aux notebooks](../../README.md)
