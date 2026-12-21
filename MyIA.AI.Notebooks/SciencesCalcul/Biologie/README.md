---
pagetitle: "Bio & Médecine — les mathématiques et les algorithmes du vivant"
---

[↑ Parcours de notebooks](../../README.md)

# Biologie — modéliser le vivant, des molécules aux populations

Comment savoir si un modèle du vivant dit quelque chose de vrai ? Un système biologique n'a pas de solution exacte écrite d'avance comme une équation de physique : il faut la construire. Cette série fait le même geste que [Physique](../Physique/README.md) — poser une question, bâtir le calcul qui y répond, puis le soumettre à une voie indépendante — sur les objets du vivant : populations, épidémies, séquences, arbres d'évolution, réseaux de gènes, neurones, structures moléculaires, mesures médicales indirectes.

Le parcours s'adresse aux étudiants en biologie, médecine, mathématiques appliquées et informatique scientifique, ainsi qu'aux enseignants qui cherchent des expériences calculables sur des données simulées à vérité connue. Python et les bases du calcul différentiel suffisent pour la première sous-série ; les autres plis indiquent leurs prérequis propres.

## Comment lire ce README — Découverte

Le principe [« Choisir sa vitesse de lecture »](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture) distingue entrée dans le sujet, approfondissements et recherche.

- **Vous découvrez** : choisissez une question dans la table du parcours principal. [Dynamiques](Dynamiques/README.md) offre la première expérience concrète — trois modèles classiques, trois contrôles indépendants, un contre-témoin qui doit échouer. [Structures](Structures/README.md) part de l'autre bout, la molécule : une chaîne peptidique construite à la main, sa liaison hydrogène, et la carte des hélices régulières ; son second carnet pose la même chaîne, réduite à deux espèces de résidus, sur un réseau carré, et en énumère toutes les conformations ; un troisième transporte le comptage des paires sur un ARN circulaire, où aucune base n'a de côté libre. [Séquences](Sequences/README.md) prend le troisième objet, la comparaison : deux récurrences écrites à partir de zéro, un contrôle par énumération exhaustive, et un juge qui ne partage ni code ni convention — la bibliothèque Biopython, sur des protéines publiques.
- **Vous approfondissez** : la section « Sous-séries » dit ce que contient chaque dossier et ce qui reste à écrire. Les plis sont indépendants ; les numéros des carnets décrivent une progression à l'intérieur d'un pli.
- **Vous explorez des fondements** : chaque carnet sépare par écrit ce qui est **mesuré** dans le carnet, ce qui est **cité** d'une source et ce qui reste **ouvert**. Cette séparation est le cœur de la méthode, plus encore que les résultats.

Aucune séquence n'est imposée entre les plis. Chaque README local porte la table complète de son pli et ses exercices.

## Méthode — le contrat des cinq points

Chaque carnet suit le même contrat, hérité de la série Physique :

1. **Modèle** — il énonce le modèle et ses hypothèses.
2. **Calcul** — il implémente l'algorithme, souvent à partir de zéro, pour qu'on voie ce qu'il fait.
3. **Contrôle indépendant** — il compare le résultat à une voie qui ne partage pas son code : solution analytique, invariant conservé, équation transcendante résolue séparément, bibliothèque de référence, valeur publiée.
4. **Contre-témoin** — il construit un cas où le contrôle doit échouer, pour montrer que ce contrôle sait échouer.
5. **Statut** — il distingue ce qui est **mesuré**, ce qui est **cité** et ce qui reste **ouvert**.

Deux règles s'y ajoutent :

- **Organe d'abord.** Quand le dépôt possède déjà le moteur d'une opération, le carnet l'appelle au lieu de le réécrire ; il ne recopie un moteur existant que sous la forme d'une copie pédagogique déclarée.
- **Données simulées d'abord**, à paramètres connus, pour vérifier qu'on retrouve la vérité. Les données réelles ne viennent qu'avec une provenance et une licence établies, chargées à l'exécution et jamais recopiées dans le dépôt. Aucune donnée de patient non publique.

### Choisir l’échelle de l’expérience

**Comment une molécule se replie-t-elle ?** Commencez par [la géométrie des hélices](Structures/Structures-01-Liaisons-Hydrogene-Squelette-Proteique-Python.ipynb) si vous voulez construire une forme à partir de contraintes locales. Deux structures en miroir conservent leurs distances. Une mesure orientée peut les distinguer. Le [repliement sur réseau](Structures/Structures-02-Repliement-Reseau-Energie-Isoperimetrie-Python.ipynb) demande ensuite de compter les formes compatibles avec une même énergie. Dans [le modèle d’ARN circulaire](Structures/Structures-03-ARN-Circulaire-Repliement-Paires-Python.ipynb), la question devient celle du nombre d’appariements optimaux. La même valeur maximale peut correspondre à plusieurs dessins.

**Comment une population change-t-elle ?** Les [modèles de dynamique](Dynamiques/Dynamiques-01-Populations-et-Epidemies-Python.ipynb) partent d’une loi d’évolution pour en calculer les conséquences. [L’évolution par sélection](Evolution/Evolution-02-Equation-Selection-Echelle-Python.ipynb) oblige à préciser aussi quelle propriété varie entre individus et à quelle échelle on la mesure. Si une moyenne augmente, est-ce parce que chaque individu a changé ou parce que les individus contribuent inégalement à la génération suivante ?

**Comment passer d’un événement à un signal collectif ?** Le parcours sur les [neurones](Neurones/Neurones-01-Le-Neurone-Python.ipynb) commence par le déclenchement d’une impulsion. Il change ensuite deux fois d’objet. On cherche d’abord ce qui fait apparaître un rythme ou un motif dans une population, puis ce que l’on peut inférer à partir des seuls signaux enregistrés. On peut entrer à ce dernier niveau avec des probabilités et du traitement du signal.

## Parcours principal — choisir une question, de la Licence à la Recherche

| Question | Pli et premier carnet | Ce qu'on y apprend | Prérequis et public | Pour approfondir |
|---|---|---|---|---|
| Comment une population ou une épidémie évolue-t-elle ? | [Dynamiques](Dynamiques/README.md) → [Populations et épidémies](Dynamiques/Dynamiques-01-Populations-et-Epidemies-Python.ipynb) | Croissance logistique et solution exacte, Lotka-Volterra et son intégrale première, SIR avec $R_0$ et taille finale ; ordre de convergence mesuré. | Licence : Python, équations différentielles ordinaires. | L'épidémie sur réseau de contacts ([Dynamiques-02](Dynamiques/Dynamiques-02-Epidemies-sur-Reseau-Python.ipynb)), les trois règles de la génétique mendélienne ([Dynamiques-03](Dynamiques/Dynamiques-03-Mendel-Sturtevant-Cartes-Geniques-Python.ipynb)), puis l'inférence des paramètres avec `Probas/PyMC/`. |
| Comment comparer et lire des séquences d'ADN ou de protéines ? | [Séquences](Sequences/README.md) → [Alignement par programmation dynamique](Sequences/Sequences-01-Alignement-Programmation-Dynamique-Python.ipynb) | Alignements global et local à brèches affines, écrits à partir de zéro et contrôlés par énumération exhaustive ; matrices de substitution construites depuis un modèle de mutation, et contrôle par la bibliothèque de référence sur des protéines publiques. La feuille suivante : recherche de motif et matrice de poids positionnelle. | Licence : algorithmique de base, probabilités. | Les HMM de profil et l'inférence du motif planté avec `Probas/Infer/`. |
| Comment l'évolution se calcule-t-elle ? | [Évolution](Evolution/README.md) → [Théorie de l'assemblage](Evolution/Evolution-01-Theorie-Assemblage-Python.ipynb) | L'indice d'assemblage — le nombre minimal de jonctions pour construire un objet — et ce que ses copies révèlent de la sélection : trois écritures indépendantes du même indice, une borne démontrée, l'espérance neutre de l'équation de sélection et ses artefacts ; le cliquet mesuré de l'avantage du sexe ; l'alphabet chimique pondéré. | Licence : probabilités, génétique de population élémentaire. | Les feuilles suivantes du pli : [l'équation de sélection à l'échelle](Evolution/Evolution-02-Equation-Selection-Echelle-Python.ipynb), [l'avantage du sexe](Evolution/Evolution-03-Avantage-Sexe-Python.ipynb) et son jumeau [C#](Evolution/Evolution-03-Avantage-Sexe-CSharp.ipynb), [l'alphabet chimique](Evolution/Evolution-04-Alphabet-Chimique-Python.ipynb) ; la dynamique des réplicateurs de `GameTheory/Dynamics/`, qui est la même mécanique. |
| Comment un réseau de gènes produit-il un comportement ? | Réseaux du vivant — à venir | Action de masse, Michaelis-Menten, Hill, interrupteur bistable, répressilateur, motifs de Turing. | Licence avancée : cinétique chimique, équations différentielles. | Les motifs de réaction-diffusion de `IIT/ICT-Series/`. |
| Comment un neurone émet-il un potentiel d'action ? | [Neurones](Neurones/README.md) → [Le neurone](Neurones/Neurones-01-Le-Neurone-Python.ipynb), puis [Signaux et complexité](Neurones/Neurones-03-Signaux-et-Complexite-Python.ipynb) | Neurones-03 calibre deux instruments de la richesse d'un signal cérébral — complexité de Lempel-Ziv et dimension fractale de Higuchi — sur des signaux simulés à vérité connue, avec un estimateur indépendant comme contre-témoin ; les [populations](Neurones/Neurones-02-Populations-et-Motifs-Python.ipynb) et l’[information échangée entre régions](Neurones/Neurones-04-Information-entre-Regions-Python.ipynb) relient le neurone aux cartes corticales. | Licence avancée : équations différentielles, analyse qualitative. | La réduction de FitzHugh-Nagumo confrontée au modèle complet. |
| Comment une molécule se replie-t-elle ? | [Structures](Structures/README.md) → [Liaisons hydrogène et squelette protéique](Structures/Structures-01-Liaisons-Hydrogene-Squelette-Proteique-Python.ipynb) | Géométrie du squelette peptidique et de la liaison hydrogène, carte des couples d'angles dièdres et familles d'hélices. Second carnet : une chaîne de résidus hydrophobes et polaires sur un réseau carré, son espace de conformations énuméré en entier, deux bornes sur le nombre de contacts, et la loi de long terme de la marche qui cherche le pli. Troisième carnet : le comptage des paires sur un ARN circulaire, par énumération exhaustive et par programme linéaire en nombres entiers, et le constat qu'à neuf bases aucun repliement n'est unique. En suite du pli, repliement d'ARN par énergie minimale. | Licence avancée : géométrie dans l'espace, algorithmique, optimisation combinatoire, marche aléatoire sur un graphe. | Les solveurs de contraintes de `Search/` et de `SymbolicAI/`. |
| Comment reconstruit-on une image ou une grandeur à partir de mesures indirectes ? | Mesure médicale — à venir | Transformée de Radon et rétroprojection filtrée, espace $k$ de l'IRM, pharmacocinétique compartimentaire, tests diagnostiques imparfaits, analyse de survie. | Master : algèbre linéaire, probabilités, statistique. | L'inférence bayésienne de `Probas/Infer/` pour l'état caché. |

Les plis marqués « à venir » sont décrits dans l'Epic de la série et se déploient une feuille à la fois. Ils n'apparaissent ici que pour situer la première sous-série dans un ensemble plus large ; aucun carnet n'est annoncé avant d'exister.

## Sous-séries — ce que contient chaque dossier

### Dynamiques — Licence

[Dynamiques](Dynamiques/README.md) mesure ce que trois modèles classiques du vivant disent réellement. [Dynamiques-01](Dynamiques/Dynamiques-01-Populations-et-Epidemies-Python.ipynb) traite la croissance logistique, le système proie-prédateur de Lotka-Volterra et le modèle SIR. Chacun reçoit un contrôle qui ne partage pas son code : la solution exacte de l'équation logistique, l'intégrale première conservée de Lotka-Volterra, la taille finale de l'épidémie obtenue par dichotomie sur une équation transcendante. Trois contre-témoins montrent que ces contrôles savent échouer — notamment un schéma d'Euler explicite trop grossier, qui viole l'invariant de Lotka-Volterra et sort même du domaine positif.

[Dynamiques-02](Dynamiques/Dynamiques-02-Epidemies-sur-Reseau-Python.ipynb) quitte la population homogène : le SIR y court sur un graphe de contacts, simulé par une file d'événements et jugé par la percolation statique. Le carnet mesure l'écart entre les deux voies, l'attribue au partage de l'horloge de guérison, et construit un anneau où la formule de seuil elle-même se trompe.

[Dynamiques-03](Dynamiques/Dynamiques-03-Mendel-Sturtevant-Cartes-Geniques-Python.ipynb) change de temps : le carnet ne simule plus une dérivée, il calcule une génération. La règle de Mendel y est un produit de deux formes linéaires, contrôlé par une énumération indépendante ; l'équilibre de Hardy-Weinberg un point fixe, contrôlé par la formule de Hardy ; la recombinaison multilocus, un théorème — l'équilibre de Robbins-Geiringer — contrôlé par l'entropie mesurée. Son contre-témoin est un couple de gènes que rien ne sépare, où la distance à l'équilibre reste figée à `0,5`.

La sous-série s'étendra à la simulation stochastique de Gillespie comparée à l'équation déterministe, et à l'inférence des paramètres d'un modèle mécaniste.

### Structures — Licence avancée

[Structures](Structures/README.md) commence par ce qui rend un repliement calculé vérifiable : la géométrie. [Structures-01](Structures/Structures-01-Liaisons-Hydrogene-Squelette-Proteique-Python.ipynb) construit une chaîne peptidique à partir de paramètres déclarés, mesure la vis d'une hélice et la compare à sa formule analytique, retrouve l'hélice $\alpha$ par un critère de liaison hydrogène à quatre conditions, et balaie la carte des couples $(\varphi,\psi)$ : `154` cases sur `5184`, en deux régions miroir, une famille d'hélices de `3,5099` à `4,1289` résidus par tour. Ses contre-témoins disent aussi ce que ce modèle ne peut pas : il est achiral, et sa liaison hydrogène n'a que des bornes supérieures de distance.

[Structures-02](Structures/Structures-02-Repliement-Reseau-Energie-Isoperimetrie-Python.ipynb) passe au pli lui-même, sur le plus petit modèle qui se calcule en entier : une chaîne de résidus hydrophobes et polaires sur un réseau carré, dont l'énergie compte les contacts entre hydrophobes. Il énumère toutes les conformations — `4067` à dix résidus, `30 073` à douze, comptées par deux algorithmes indépendants — démontre deux bornes sur le nombre de contacts et les éprouve sur les `1024` séquences de dix résidus, décrit le paysage d'énergie d'une séquence, `92` minima locaux dont `90` hors du pli natif, et calcule exactement la loi de long terme de la marche biaisée, qui n'est pas la loi de Gibbs.

[Structures-03](Structures/Structures-03-ARN-Circulaire-Repliement-Paires-Python.ipynb) change de molécule : l'ARN circulaire, la forme sous laquelle se répliquent les viroïdes. La récurrence de comptage de Nussinov y est transportée sur le cercle, où la boucle minimale s'applique aussi à la paire qui enjambe l'origine. Le carnet démontre ce que le cercle change à l'optimum, le mesure par énumération exhaustive et par programme linéaire en nombres entiers, et établit qu'un nombre de structures ne désigne pas une structure : à neuf bases, aucune des 510 séquences A/U n'admet de repliement unique.

La sous-série s'étendra au repliement d'ARN par minimisation d'une énergie, et à l'apprentissage sur des graphes de protéines.

### Séquences — Licence

[Séquences](Sequences/README.md) prend la comparaison comme objet. [Séquences-01](Sequences/Sequences-01-Alignement-Programmation-Dynamique-Python.ipynb) écrit à la main l'alignement global et l'alignement local à brèches affines, puis les confronte à deux voies qui ne partagent pas leur code : l'énumération de tous les alignements — `900` paires de séquences à deux lettres, `127 180` alignements, écart maximal `0.0` — et la bibliothèque Biopython, sur deux insulines et deux globines, où les scores coïncident exactement. La matrice de substitution est construite depuis un modèle de mutation déclaré, et son score moyen vérifié contre l'information mutuelle calculée ; la simulation à vérité connue donne la part des sites homologues que l'alignement retrouve, de `0,996` à `0,592` selon la distance. Ses contre-témoins disent ce que les contrôles savent voir : un glouton s'écarte de l'optimum sur `97` paires sur `100`, une récurrence fautive est relevée deux fois, et le contrôle de vérité échoue à grande distance.

[Séquences-02](Sequences/Sequences-02-Recherche-Motif-Poids-Positionnel-Python.ipynb) passe de la comparaison de deux chaînes à la recherche d’un motif par matrice de poids positionnelle. Le problème inverse consiste à inférer le motif planté, en lien avec [Infer](../../Probas/Infer/README.md). Les modèles de profil et les heuristiques de graines offrent deux prolongements.

### Évolution — comment comparer deux histoires de construction ?

Dans [la théorie de l’assemblage](Evolution/Evolution-01-Theorie-Assemblage-Python.ipynb), décomposez un objet en parties et notez lesquelles peuvent resservir. La longueur de la description finale ne vous dit pas combien d’étapes ont été nécessaires si des parties déjà construites sont réutilisables. Le décompte dépend de ce qui est admis au départ et des opérations autorisées.

[La sélection à plusieurs échelles](Evolution/Evolution-02-Equation-Selection-Echelle-Python.ipynb) conduit à distinguer les changements au sein des groupes et les différences de contribution entre groupes. Dans [l’étude de la reproduction sexuée](Evolution/Evolution-03-Avantage-Sexe-Python.ipynb), identifiez le coût du mode de reproduction et la quantité choisie pour comparer ses effets. Enfin, [l’alphabet chimique](Evolution/Evolution-04-Alphabet-Chimique-Python.ipynb) ramène à la question de départ. Quelles constructions compare-t-on quand on modifie les briques disponibles ? Pour discuter de ces résultats, gardez avec chaque mesure la définition de l’objet et les hypothèses du modèle.

### Neurones — de l’excitabilité à l’information partagée

[Le premier carnet](Neurones/Neurones-01-Le-Neurone-Python.ipynb) compare sous Brian2 les modèles de Hodgkin et Huxley, de FitzHugh et Nagumo et d’intégration jusqu’au seuil. Confrontez le détail du potentiel d’action, le mouvement dans le plan de phase et l’instant d’émission. Ces descriptions ne gardent pas le même détail du mécanisme. Les équations différentielles et la lecture d’un portrait de phase préparent à [l’étude des populations](Neurones/Neurones-02-Populations-et-Motifs-Python.ipynb). Le couplage entre excitation et inhibition y produit plusieurs régimes stationnaires, des oscillations et des motifs dans l’espace.

Avec [les signaux simulés](Neurones/Neurones-03-Signaux-et-Complexite-Python.ipynb), on connaît le mode de fabrication de la série temporelle. Lempel-Ziv mesure sa compressibilité, Higuchi sa rugosité à plusieurs échelles. Modifier la longueur ou l’échantillonnage du signal peut affecter les estimations. Pour [l’information entre régions](Neurones/Neurones-04-Information-entre-Regions-Python.ipynb), partez plutôt d’une table de probabilités. Si deux régions donnent la même indication sur une cible, les additionner compterait deux fois cette information. Si la cible dépend de leur combinaison, les examiner isolément pourrait la faire disparaître. La décomposition partielle de l’information apprend à distinguer ces deux situations.

### Les deux autres plis

Réseaux du vivant et Mesure médicale sont décrits dans la table du parcours principal. Leurs carnets ne sont pas encore écrits ; leurs dossiers apparaîtront avec leur première feuille, et non avant.

## Approfondissements — quelle conclusion résiste au changement de méthode ?

Prenez [l’alignement de séquences](Sequences/Sequences-01-Alignement-Programmation-Dynamique-Python.ipynb) et [la recherche de motifs](Sequences/Sequences-02-Recherche-Motif-Poids-Positionnel-Python.ipynb). Dans le premier cas, le calcul retrouve un chemin dans une grille de scores. Dans le second, une matrice indique à quelles positions une lettre pèse sur le score. Un calcul indépendant peut confirmer le maximum dans les deux cas. Il faut encore justifier les pénalités d’alignement ou les fréquences de référence utilisées pour donner au score une interprétation biologique. Faites cette distinction avant d’étendre une conclusion obtenue sur des données de démonstration.

## Liens avec les autres séries

- **Physique** reste une série autonome, et c'est délibéré. Les deux séries se répondent par la méthode plus que par le contenu : certaines équations aux dérivées partielles de la biologie — réaction-diffusion, câble neuronal — réutilisent les schémas que [Physique/Numerique](../Physique/Numerique/README.md) mesure déjà.
- **GameTheory/Dynamics** porte la dynamique des réplicateurs, qui est la mécanique de sélection de l'évolution ; le pli Évolution y renverra plutôt que de la réécrire.
- **Probas** porte l'inférence bayésienne (`Probas/PyMC/`, `Probas/Infer/`), dont les plis Dynamiques, Séquences et Mesure médicale ont besoin.
- **IIT/ICT-Series** porte la réaction-diffusion de Gray-Scott, organe du pli Réseaux du vivant.
- **NLP** porte un HMM-Viterbi, dont le pli Séquences est proche.

## Installation — pratique, tous niveaux

Les carnets de Dynamiques, de Structures, de Séquences, d'Évolution et de Neurones tournent sur le noyau `python3` (Evolution-03-C# sur `.net-csharp`), sans GPU, et sont livrés avec leurs sorties. Dynamiques-01 et Structures-01 demandent NumPy, SciPy et Matplotlib ; Dynamiques-02 se contente de NumPy et de la bibliothèque standard (`heapq`), aucune bibliothèque de graphes n'étant employée à dessein ; Dynamiques-03 se contente de NumPy et de la bibliothèque standard ; Séquences-01 demande NumPy, Matplotlib et Biopython ; Evolution-01, Evolution-02 et Evolution-04 demandent NumPy, Matplotlib et l'organe `ict.assembly_index` de la série ICT ; Evolution-03 et Neurones-03 se contentent de NumPy et de Matplotlib. Seul Séquences-01 appelle le réseau, une fois, pour charger quatre séquences publiques.

Depuis la racine du dépôt :

```bash
python -m venv .venv-biomedecine
source .venv-biomedecine/bin/activate
python -m pip install jupyterlab ipykernel numpy scipy matplotlib biopython
python -m ipykernel install --user --name coursia-biomedecine --display-name "Python — Bio & Médecine"
jupyter lab MyIA.AI.Notebooks/SciencesCalcul/Biologie/Dynamiques/Dynamiques-01-Populations-et-Epidemies-Python.ipynb
jupyter lab MyIA.AI.Notebooks/SciencesCalcul/Biologie/Dynamiques/Dynamiques-02-Epidemies-sur-Reseau-Python.ipynb
jupyter lab MyIA.AI.Notebooks/SciencesCalcul/Biologie/Dynamiques/Dynamiques-03-Mendel-Sturtevant-Cartes-Geniques-Python.ipynb
jupyter lab MyIA.AI.Notebooks/SciencesCalcul/Biologie/Structures/Structures-01-Liaisons-Hydrogene-Squelette-Proteique-Python.ipynb
jupyter lab MyIA.AI.Notebooks/SciencesCalcul/Biologie/Structures/Structures-02-Repliement-Reseau-Energie-Isoperimetrie-Python.ipynb
jupyter lab MyIA.AI.Notebooks/SciencesCalcul/Biologie/Structures/Structures-03-ARN-Circulaire-Repliement-Paires-Python.ipynb
jupyter lab MyIA.AI.Notebooks/SciencesCalcul/Biologie/Sequences/Sequences-01-Alignement-Programmation-Dynamique-Python.ipynb
```

Sous Windows, activer l'environnement avec `.\.venv-biomedecine\Scripts\Activate.ps1`. Sélectionner le noyau « Python — Bio & Médecine », puis exécuter les cellules dans l'ordre. Les [commandes communes](../../../docs/reference/common-commands.md) complètent l'aide à l'environnement.

Les plis à venir ajouteront leurs dépendances : `networkx` pour les réseaux, `scikit-survival` pour l'analyse de survie. Aucun GPU n'est requis.

## Statut et gouvernance

- Un carnet ne se déclare livré qu'exécuté de bout en bout, avec ses sorties réelles committées.
- Les totaux de la série et du dépôt appartiennent à la régénération automatique du catalogue ; ce README ne les recopie pas.
- Les applications cliniques et les métiers du soin ne relèvent pas de cette série : elle enseigne les modèles et les algorithmes du vivant, pas un parcours métier, et ne formule aucune recommandation clinique.

[Retour aux notebooks](../../README.md) · [Catalogue du dépôt](../../../COURSE_CATALOG.generated.md) · [Licence](../../../LICENSE)
