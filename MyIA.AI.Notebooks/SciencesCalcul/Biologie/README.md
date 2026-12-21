---
pagetitle: "Bio & Médecine — les mathématiques et les algorithmes du vivant"
---

# Biologie — Que vérifie-t-on quand on vérifie un modèle du vivant ?

[↑ Sciences et calcul](../README.md) · [Parcours de notebooks](../../README.md) · [Catalogue](../../../COURSE_CATALOG.generated.md)

Au terme de la simulation, le détecteur n’a enregistré aucune impulsion. Le courant est-il trop faible ? Avant de l’augmenter, regardez combien de temps le programme a laissé au neurone pour réagir. Dans [le premier carnet de Neurones](Neurones/Neurones-01-Le-Neurone-Python.ipynb), l’observation dure 400 millisecondes. Si on la prolonge en gardant le même courant, le signal franchit le seuil de détection à **734,34 millisecondes**.

Le premier calcul répondait exactement à la question « Y a-t-il eu une décharge pendant ces 400 millisecondes ? » On allait pourtant lui faire dire quelque chose de beaucoup plus général sur le neurone. Comment repérer ce glissement lorsqu’on étudie une population, une suite de lettres ou une forme dans l’espace ?

Le parcours propose de faire une prédiction **avant** de lire le résultat. Une quantité doit rester constante. Un score doit être le meilleur parmi tous les chemins possibles. Un motif doit disparaître si l’on défait les connexions qui le maintiennent. On peut alors chercher une raison précise de faire confiance au calcul et une expérience qui montrerait où s’arrête cette confiance.

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture).

- **Pour une première rencontre**, suivez [les deux hélices](#le-test-du-miroir). Une réflexion dans un miroir suffit à comprendre pourquoi des mesures très précises peuvent laisser deux réponses.
- **Pour un cours de licence**, choisissez dans le [parcours principal](#parcours-principal--du-modèle-au-contrôle) une question adaptée aux outils que vous connaissez. Chaque ligne mène au guide de la sous-série et à un premier carnet. Les sorties enregistrées se lisent sans installation.
- **Pour un projet de master**, partez d’un résultat qui vous surprend. Cherchez une seconde façon de l’obtenir, puis un cas où les deux calculs devraient diverger. La [couverture de Markov](#ce-que-la-frontière-laisse-passer) donne un exemple sur une loi de probabilité connue.

## Parcours principal — Du modèle au contrôle

| # | Sous-série et premier carnet | Ce qu'on y apprend | Public et prérequis | Pour approfondir |
|---|---|---|---|---|
| 1 | [Structures](Structures/README.md) · [La géométrie d’une hélice](Structures/Structures-01-Liaisons-Hydrogene-Squelette-Proteique-Python.ipynb) | Repérer les formes qu’un ensemble de contraintes ne permet pas de départager. | Licence, géométrie dans l’espace | [Le test du miroir](#le-test-du-miroir) |
| 2 | [Dynamiques](Dynamiques/README.md) · [Populations et épidémies](Dynamiques/Dynamiques-01-Populations-et-Epidemies-Python.ipynb) | Contrôler une trajectoire même quand on ne connaît pas la solution à chaque instant. | Licence, équations différentielles | [La dérive du calcul](#une-trajectoire-qui-reste-positive) |
| 3 | [Séquences](Sequences/README.md) · [Alignement](Sequences/Sequences-01-Alignement-Programmation-Dynamique-Python.ipynb) | Vérifier un optimum par dénombrement, puis évaluer ce que cet optimum permet de retrouver. | Licence, récurrences et probabilités | [Les deux dénominateurs](#le-meilleur-score-et-la-bonne-réponse) |
| 4 | [Évolution](Evolution/README.md) · [Théorie de l’assemblage](Evolution/Evolution-01-Theorie-Assemblage-Python.ipynb) | Démontrer qu’une construction est minimale et examiner ce qui reste disponible pour la suivante. | Licence avancée, combinatoire et espérance | [Deux constructions](#ce-qui-reste-après-la-dernière-jonction) |
| 5 | [Neurones](Neurones/README.md) · [Le neurone](Neurones/Neurones-01-Le-Neurone-Python.ipynb) | Passer d’une impulsion à une population, puis choisir ce que l’on veut mesurer sur son activité. | Licence avancée à master, systèmes dynamiques et probabilités | [La durée et la forme du signal](#du-seuil-à-la-durée-dobservation) |

### Un fil pour les travaux pratiques

Gardez une page de notes en cinq parties. Ce sont les mêmes questions que dans la [série Physique](../Physique/README.md).

1. **Modèle.** Quelle hypothèse rend le problème calculable ? Que laisse-t-elle de côté ?
2. **Calcul.** Quelle grandeur sort du programme ? Précisez l’unité, le domaine exploré et, pour une simulation, la durée de l’observation.
3. **Contrôle indépendant.** Quelle valeur, symétrie ou limite peut-on obtenir par un autre raisonnement ?
4. **Contre-témoin.** Quel changement devrait faire échouer le contrôle ? S’il réussit encore, examinez ce qui lui échappe.
5. **Statut.** Séparez ce que les sorties permettent de mesurer, ce que les sources citées établissent et la question encore ouverte.

## Approfondissements — Licence et master

### Le test du miroir

Imaginez une hélice qui tourne vers la droite. Son image tourne vers la gauche. En passant de l’une à l’autre, vous avez conservé les distances entre les points et les angles non orientés. Un critère qui s’appuie sur ces seules mesures saura-t-il choisir ?

Dans [Structures](Structures/README.md), les conditions de distance retiennent 178 cases sur la carte des angles. Les conditions angulaires en éliminent 24. Les 154 restantes se répartissent en **deux régions de 77 cases**, images l’une de l’autre. On a resserré la sélection sans lever l’ambiguïté. Une torsion signée, elle, change de signe dans le miroir.

Le [quadrillage du deuxième carnet](Structures/Structures-02-Repliement-Reseau-Energie-Isoperimetrie-Python.ipynb) introduit une autre raison de se méfier d’une réponse unique. Quelles configurations visite-t-on le plus souvent ? Donnez la même énergie à toutes et choisissez à chaque pas uniformément parmi les voisines de la configuration courante. Sur une composante connexe du graphe non orienté, la fréquence de visite à long terme reste proportionnelle au nombre de voisins. La [version C#](Structures/Structures-02-Repliement-Reseau-Energie-Isoperimetrie-CSharp.ipynb) permet de confronter les dénombrements exacts avant de comparer les tirages.

Sur [le cercle du troisième carnet](Structures/Structures-03-ARN-Circulaire-Repliement-Paires-Python.ipynb), il suffit de tourner la feuille pour changer le point de départ. Le maximum doit rester le même. Pour savoir si ce maximum détermine un dessin, il faut aussi compter combien de dessins l’atteignent.

### Une trajectoire qui reste positive

La croissance logistique offre un premier étalon. Sa solution explicite permet de mesurer l’erreur numérique. Dans [Dynamiques](Dynamiques/README.md), quand le pas de la méthode d’Euler passe de 0,5 à 0,25, l’erreur maximale passe de 6,12 à 3,10. On retrouve presque la division par deux attendue pour une méthode d’ordre un.

Pour les proies et les prédateurs, le carnet change de contrôle. Une expression calculée à partir des deux effectifs doit garder sa valeur initiale. Avec un pas de 0,1, les deux populations restent positives et pourtant l’écart maximal atteint environ **quinze fois la valeur initiale** de cet invariant. La [version C#](Dynamiques/Dynamiques-01-Populations-et-Epidemies-CSharp.ipynb) permet de suivre le choix d’un pas adaptatif. Dans le modèle SIR, on dispose encore d’une autre vérification. La valeur finale peut se calculer directement, sans parcourir toute la trajectoire.

En passant [aux graphes](Dynamiques/Dynamiques-02-Epidemies-sur-Reseau-Python.ipynb), c’est l’hypothèse d’indépendance qui devient visible. Deux descriptions aléatoires donnent des moyennes voisines dans un premier essai. Leur écart grandit lorsque plusieurs liens partagent la même horloge. La [simulation en C#](Dynamiques/Dynamiques-02-Epidemies-sur-Reseau-CSharp.ipynb) retrouve ce contraste avec d’autres tirages.

Dans [le calcul par générations](Dynamiques/Dynamiques-03-Mendel-Sturtevant-Cartes-Geniques-Python.ipynb), on cherche enfin une distribution qui se reproduit à l’étape suivante. C’est la définition d’un point fixe. Ce changement de perspective ramène à la marche sur le quadrillage, où l’on cherchait aussi une distribution inchangée par un pas de calcul.

### Le meilleur score et la bonne réponse

Pour comparer deux mots, on peut dessiner un chemin dans une grille. Les pas diagonaux mettent deux lettres en regard. Les autres laissent une place vide. Sur des mots très courts, il est encore possible d’énumérer les chemins pour contrôler la programmation dynamique. Dans [Séquences](Sequences/README.md), les deux calculs s’accordent sur les 900 paires de l’essai global. Une règle qui choisit à chaque pas le gain immédiat le plus élevé manque l’optimum sur 97 des 100 paires de son propre essai.

Supposons le calcul du maximum irréprochable. Avons-nous pour autant retrouvé ce que nous cherchions ? Dans le [deuxième carnet](Sequences/Sequences-02-Recherche-Motif-Poids-Positionnel-Python.ipynb), les données simulées permettent de connaître la bonne réponse à l’avance. Le détecteur donne 89 réponses et en localise 88 correctement, à deux positions près. Présenté à deux publics, le même bilan peut prendre deux formes.

| Question | Calcul | Lecture |
|---|---:|---|
| Quand le détecteur répond, quelle proportion de ses réponses est bien localisée ? | 88 / 89 | **98,9 % de précision** |
| Parmi les emplacements connus, quelle proportion retrouve-t-il ? | 88 / 200 | **44 % de rappel** |

La première ligne aide à décider quelle confiance accorder à une réponse. La seconde indique ce qu’on risque de manquer. En passant à la [version C#](Sequences/Sequences-02-Recherche-Motif-Poids-Positionnel-CSharp.ipynb), comparez d’abord les scores obtenus sur les mêmes exemples, puis examinez le rôle des tirages dans le choix du seuil.

### Ce qui reste après la dernière jonction

Voici deux façons de construire le mot `0111111` à partir des caractères `0` et `1`. Chaque jonction colle deux morceaux disponibles et laisse le résultat à disposition. Un même morceau peut servir deux fois.

| Construction | Première jonction | Deuxième | Troisième | Quatrième |
|---|---|---|---|---|
| Allonger la suite de `1` | `11` | `1111` | `111111` | `0111111` |
| Allonger le début du mot | `11` | `011` | `01111` | `0111111` |

Trois jonctions auraient-elles suffi ? La première donne un morceau de longueur deux. La deuxième permet d’atteindre quatre caractères au maximum. Pour atteindre sept au troisième coup, il faudrait donc avoir déjà construit un morceau de trois et un de quatre. Une seule des deux premières jonctions a pu fournir un morceau aussi long. **Le coût minimal est donc quatre**, quel que soit le chemin du tableau.

Dans la dernière expérience du [carnet d’assemblage](Evolution/Evolution-01-Theorie-Assemblage-Python.ipynb), on conserve les morceaux intermédiaires. Chaque tour forme toutes les concaténations possibles à partir des morceaux disponibles au début du tour. Les résultats rejoignent le répertoire pour le tour suivant. On compte seulement les mots qui apparaissent pour la première fois au second tour. Les deux lignes donnent alors **553 et 961 mots nouveaux**. Les deux constructions ont le même coût, mais elles laissent des morceaux différents. C’est ce qui change la suite des possibilités. Attention à l’unité de compte. Deux tours peuvent mobiliser bien plus de deux jonctions individuelles.

[Évolution](Evolution/README.md) pose ensuite la question du recensement. Si une collection contient beaucoup de copies, combien en aurait-on déjà obtenu par hasard ? Dans [l’expérience de tirage](Evolution/Evolution-02-Equation-Selection-Echelle-Python.ipynb), on observe 184 types distincts parmi 200 objets. Les 840 autres types du catalogue n’apparaissent jamais. Oublier de les exclure d’une somme définie sur les seuls présents suffit à en changer le signe.

La [population finie](Evolution/Evolution-03-Avantage-Sexe-Python.ipynb) et sa [variante C#](Evolution/Evolution-03-Avantage-Sexe-CSharp.ipynb) permettent de séparer ce que les règles rendent irréversible de la fréquence des changements observés. Dans [l’alphabet pondéré](Evolution/Evolution-04-Alphabet-Chimique-Python.ipynb), renommer chaque symbole de façon réversible conserve le coût de construction. Additionner les poids, en revanche, fait perdre l’ordre des lettres.

### Du seuil à la durée d’observation

Revenez au [neurone de l’ouverture](Neurones/Neurones-01-Le-Neurone-Python.ipynb). Dans le modèle de FitzHugh-Nagumo, la première perte de stabilité de l’équilibre se situe vers 0,29666 en unités de courant du modèle. À 0,3, la trajectoire met encore plus de 700 millisecondes à franchir le seuil choisi. Le calcul de stabilité décrit le voisinage d’un équilibre. Le détecteur attend que la trajectoire atteigne un niveau fixé à l’avance.

Avec une [population disposée en anneau](Neurones/Neurones-02-Populations-et-Motifs-Python.ipynb), une zone reste active après l’arrêt du stimulus. Sur la figure déroulée, elle apparaît en haut et en bas de l’image. Rapprochez les deux bords pour retrouver une seule zone. Après 25 secondes, son amplitude vaut 1,248. Quand on mélange les connexions en conservant le nombre de voisins, elle tombe à 0,0119. Dans cet essai, la disposition des liens compte autant pour l’interprétation du graphique que pour celle du calcul.

Comment résumer une courbe entière ? Dans [Signaux et complexité](Neurones/Neurones-03-Signaux-et-Complexite-Python.ipynb), deux signaux synthétiques donnent le même nombre de facteurs de Lempel-Ziv par point après conversion en bits, à la précision affichée. En mesurant leur rugosité à plusieurs échelles, on retrouve pourtant des dimensions différentes, 1,302 et 1,499, proches des valeurs de référence 1,3 et 1,5. Ce que l’on garde d’un signal dépend de la question posée à l’instrument.

### Ce que la frontière laisse passer

Lorsqu’on connaît une région d’un système, que peut-on en déduire sur une autre ? Et si l’on connaît déjà les états qui les relient, qu’apprend-on encore ? Dans [Information entre régions](Neurones/Neurones-04-Information-entre-Regions-Python.ipynb), on commence par des distributions construites. Deux bits indépendants et équilibrés permettent ensemble de dire s’ils diffèrent. Chacun pris isolément laisse la réponse entièrement incertaine. C’est un exemple de **synergie**.

La dernière étude du carnet introduit une **couverture de Markov**. Dans ce modèle, un état sensoriel et un état actif forment une frontière entre l’intérieur du système et l’extérieur à l’instant suivant. À lui seul, l’état intérieur renseigne sur cet extérieur futur à hauteur de 0,416 bit environ. Si l’on connaît déjà l’état sensoriel, l’information supplémentaire tombe à 0,062 bit. Si l’on connaît aussi l’état actif, elle s’annule à la précision du calcul.

Ajoutons une liaison directe de l’extérieur présent vers l’intérieur présent. Même en connaissant les deux états de la frontière, on retrouve alors une dépendance avec l’extérieur futur. Le carnet permet aussi d’observer ce que le hasard peut imiter. Sans liaison directe, la valeur exacte est nulle, mais l’estimation moyenne sur vingt échantillons de 2 000 tirages atteint 0,00127 bit. Ce chiffre dépend de l’estimateur et de la taille des échantillons. Quel écart accepteriez-vous avant de mettre en cause la frontière ?

## Installation — Pratique

Les résultats se lisent directement dans les carnets. Pour commencer avec les expériences numériques de Dynamiques, ouvrez un environnement Python isolé depuis la racine du dépôt. Les commandes suivantes utilisent un shell Bash.

```bash
python -m venv .venv-biomedecine
source .venv-biomedecine/bin/activate
python -m pip install jupyterlab ipykernel numpy scipy matplotlib
python -m jupyter lab MyIA.AI.Notebooks/SciencesCalcul/Biologie
```

Sous PowerShell, activez l’environnement avec `.\.venv-biomedecine\Scripts\Activate.ps1`. Sélectionnez le noyau de cet environnement. Pour les variantes C#, consultez la [configuration de .NET Interactive](../../../docs/reference/kernels-runtime.md).

Les guides locaux précisent les compléments nécessaires. [Séquences](Sequences/README.md) utilise Biopython et le dernier contrôle du premier carnet consulte des données publiques en ligne. [Structures](Structures/README.md) emploie notamment le solveur `scipy.optimize.milp`. Pour [Neurones](Neurones/README.md), vérifiez les versions de Python, de Brian2 et de `dit` selon le carnet. Conservez l’arborescence du dépôt pour que Neurones et Évolution puissent retrouver les [modules partagés de la série ICT](../../IIT/ICT-Series/README.md).

## Pour aller plus loin — Recherche

- **Comment reconnaître deux modèles impossibles à départager avec la seule valeur finale ?** Les [méthodes numériques de Physique](../Physique/Numerique/README.md) aident à estimer l’erreur de calcul. [L’inférence probabiliste](../../Probas/Infer/README.md) et [PyMC](../../Probas/PyMC/README.md) permettent d’aborder l’incertitude sur les paramètres.
- **Que vaut un optimum quand plusieurs chemins l’atteignent ?** Comparez le [décodage de Viterbi](../../NLP/03-HMM-Viterbi.ipynb) aux chemins de la grille de Séquences. Les séries [Recherche](../../Search/README.md) et [Intelligence artificielle symbolique](../../SymbolicAI/README.md) donnent d’autres moyens d’explorer ou de contraindre cet espace.
- **Quand une régularité collective peut-elle apparaître ?** Poursuivez le travail sur les populations avec [la dynamique des réplicateurs](../../GameTheory/Dynamics/README.md), celui sur les motifs avec [la morphogenèse](../../IIT/ICT-Series/ICT-06c-Turing1952-Thom-Morphogenese-Python.ipynb) et celui sur les échanges d’information avec [les conventions de signalisation](../../IIT/ICT-Series/ICT-26-SignalingConvention-Python.ipynb).

Les réseaux de régulation du vivant et la reconstruction d’une image médicale à partir de mesures indirectes sont des pistes de prolongement. Aucune sous-série dédiée à ces deux sujets ne figure encore dans ce dossier. Le parcours porte sur la modélisation et le calcul scientifique. Les valeurs tirées des simulations n’ont aucune portée diagnostique.

## Ressources — Tous niveaux

[Commandes communes](../../../docs/reference/common-commands.md) · [Catalogue des carnets](../../../COURSE_CATALOG.generated.md) · [Licence](../../../LICENSE) · [Retour aux notebooks](../../README.md)
