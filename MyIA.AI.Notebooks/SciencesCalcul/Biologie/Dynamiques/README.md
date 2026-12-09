# Dynamiques — trois modèles du vivant, trois contrôles qui savent échouer

[↑ Bio & Médecine](../README.md)

Une équation différentielle en biologie ne se juge pas à l'allure de sa courbe. Une trajectoire qui « ressemble » à un cycle peut violer la structure qui la gouverne ; une épidémie qui s'éteint peut s'éteindre pour la mauvaise raison. Cette sous-série prend trois modèles classiques du vivant et leur donne à chacun un juge extérieur : une solution exacte, une quantité conservée, une équation résolue sans intégrer le système. Puis elle construit un cas où ce juge doit échouer, pour montrer qu'il sait le faire.

Les deux premières feuilles suivent ce programme sur deux terrains différents. Dynamiques-01 travaille en population homogène, où le mélange est parfait ; Dynamiques-02 abandonne cette hypothèse et fait courir l'épidémie sur un graphe de contacts, dont la forme décide à quelle valeur bascule la flambée. La troisième feuille change de terrain et de temps : elle ne simule plus une dérivée, elle calcule une génération. Elle applique le même contrat à trois règles de la génétique mendélienne — la règle de Mendel, l'équilibre de Hardy-Weinberg, le postulat de Sturtevant.

Les carnets s'adressent à un étudiant de licence qui connaît Python et les équations différentielles ordinaires. Aucune connaissance préalable de la dynamique des populations n'est supposée : chaque modèle est introduit, avec ses hypothèses et ce qu'elles laissent de côté. Dynamiques-03 s'adresse à un étudiant qui sait manier une matrice et compter des probabilités discrètes ; il ne résout aucune équation différentielle.

## Comment lire ce README — Découverte

Le principe [« Choisir sa vitesse de lecture »](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture) distingue le parcours principal, les approfondissements et les prolongements de recherche.

- **Vous découvrez** : commencez par Dynamiques-01. Trois modèles, trois contrôles, trois contre-témoins, dans l'ordre du carnet.
- **Vous creusez un palier** : la section « Approfondissements » dit ce que chaque section mesure et ce qu'elle laisse ouvert.
- **Vous cherchez la recherche en cours** : « Pour aller plus loin » nomme les extensions prévues de la sous-série et les questions qu'elles ouvrent.

## Parcours principal — Licence

| # | Notebook | Ce qu'on y apprend | Public | Pour approfondir |
|---|---|---|---|---|
| 01 | [Dynamiques-01 — Populations et épidémies : trois modèles, trois contrôles indépendants](Dynamiques-01-Populations-et-Epidemies-Python.ipynb) · [jumeau C#](Dynamiques-01-Populations-et-Epidemies-CSharp.ipynb) | La croissance logistique et sa solution exacte, retrouvée à `6,3e-08` près sur 400 points. Le système proie-prédateur de Lotka-Volterra et son intégrale première $H = \delta x - \gamma \ln x + \beta y - \alpha \ln y$, maintenue à `1,66e-10` en relatif. Le SIR, son seuil $R_0 = 2{,}5$, son pic à `233 487` infectieux (23,35 % de la population) au jour 56, et sa taille finale `892 646`, obtenue deux fois par des voies indépendantes à `0,2` personne près. L'ordre de convergence d'Euler explicite, mesuré par régression log-log entre `0,94` et `0,98`. | Licence : Python, équations différentielles ordinaires. Outils : numpy, scipy, matplotlib. | Les trois exercices, puis Dynamiques-02 et les extensions de la sous-série (voir « Pour aller plus loin »). |
| 02 | [Dynamiques-02 — Épidémies sur réseau : le seuil que les degrés décident](Dynamiques-02-Epidemies-sur-Reseau-Python.ipynb) · [Version C#](Dynamiques-02-Epidemies-sur-Reseau-CSharp.ipynb) | Un SIR sur graphe de contacts, simulé par une file d'événements et jugé par la percolation statique (union-find). Les deux voies s'accordent à `0,0136` près quand chaque arête transmet indépendamment, et divergent de `0,1645` quand une horloge de guérison partagée corrèle les arêtes d'un même sujet. Le contre-témoin : un anneau triangulé où la formule de seuil annonce une flambée à `0,3333` alors que `2,97 %` de la population bascule à $T = 0{,}60$, contre `88,0 %` sur un réseau aléatoire de même degré moyen. Ces deux écarts et ces deux parts de population sont ceux du carnet Python ; le jumeau C#, à générateur distinct, mesure `0,0142`, `0,1490`, `3,02 %` et `87,5 %` — mêmes conclusions. | Licence : Python ou C#, probabilités élémentaires. Outils : numpy et `heapq` côté Python ; BCL pure côté C#, sans paquet NuGet. | Les trois exercices (bimodalité au seuil, seuils par dichotomie, réparation de l'anneau), puis les extensions de la sous-série. |
| 03 | [Dynamiques-03 — Mendel, Hardy-Weinberg, Sturtevant : ce que trois règles calculent](Dynamiques-03-Mendel-Sturtevant-Cartes-Geniques-Python.ipynb) | La règle de Mendel comme produit de deux formes linéaires : deux hétérozygotes donnent `0,25 : 0,5 : 0,25`, et l'énumération indépendante des quatre issues rend le même rapport `3,0` entre rouges et blancs. L'équilibre de Hardy-Weinberg comme point fixe : depuis `0,5 : 0,2 : 0,3`, la génération suivante vaut `0,36 : 0,48 : 0,16` et n'y bouge plus ; à l'équilibre, `q²` et `pr` valent tous deux `0,0441`. Une recombinaison sur six locus converge vers l'équilibre de Robbins-Geiringer : la distance tombe de `0,96875` à `0,064366` en douze tours, l'entropie monte de `0,693147` à `4,147054` pour un maximum de `4,158883`. Le contre-témoin : deux locus que rien ne sépare laissent la distance à l'équilibre complet à `0,5`, tandis que la distance au produit par blocs décroît jusqu'à `3,2e-07` après quarante tours — un niveau que le calcul en flottants n'atteint pas (`2,44e-06`) et que le carnet mesure en fractions exactes. Une fréquence de séparation n'est une distance que sous une coupure unique, où le résidu triangulaire vaut `0,0` ; sous un processus de Poisson il vaut `-0,199788`. Trois critères de reconstruction de l'ordre y sont jugés après réétiquetage aléatoire des gènes : sous la coupure unique, l'ordre hors paquet serré est acquis dès vingt progénies, mais l'ordre exact n'est retrouvé qu'entre `0,80` et `0,92` à mille ; sous Poisson, le plus robuste des trois est la longueur totale (`0,66` à mille progénies, contre `0,41` et `0,44`). | Licence : Python, algèbre linéaire élémentaire, probabilités discrètes. Outils : numpy et la bibliothèque standard. | Les trois exercices (génération suivante, croisement unique, relation d'entre), puis les extensions de la sous-série. |

Trois carnets. Les feuilles suivantes — simulation stochastique de Gillespie comparée à l'équation déterministe, inférence des paramètres — viendront s'ajouter ici.

## Approfondissements — Licence avancée

### Autour de 01 : trois contrôles, trois natures

Le carnet ne répète pas trois fois le même contrôle. Il en emploie trois de natures différentes, et c'est cette variété qui fait sa valeur pédagogique.

**Une solution exacte.** La logistique $dN/dt = rN(1-N/K)$ s'intègre à la main. Sa forme close sert de juge à un intégrateur adaptatif, réglé à `rtol = 1e-10`. L'écart maximal mesuré porte donc sur l'intégrateur, pas sur le modèle.

**Une quantité conservée.** Lotka-Volterra n'a pas de solution élémentaire, mais il possède une intégrale première : $H$ est constant le long des trajectoires exactes. Un intégrateur qui respecte la structure maintient $H$ ; celui qui la viole dérive, même s'il dessine une boucle plausible. Le carnet mesure `1,66e-10` de dérive relative pour l'intégrateur adaptatif.

**Une équation sans intégration.** La taille finale d'une épidémie SIR vérifie $S_\infty = S_0 \exp(-R_0 (N - S_\infty)/N)$. Cette équation transcendante se résout par dichotomie, sans jamais toucher au système différentiel. La comparaison porte donc sur deux calculs qui ne partagent ni code, ni méthode, ni erreur d'arrondi.

### Autour de 01 : les contre-témoins, et ce qu'ils attrapent

Un contrôle qui ne sait pas échouer ne prouve rien. Le carnet construit trois cas d'échec.

- **Euler explicite contre la logistique.** L'erreur décroît comme le pas : `22,96` pour `h = 2`, `11,74` pour `h = 1`, `6,12` pour `h = 0,5`, `3,10` pour `h = 0,25`. Le rapport des erreurs successives vaut entre `1,92` et `1,98` quand le pas est divisé par deux — l'ordre un du schéma est mesuré, pas supposé.
- **Euler explicite contre l'invariant de Lotka-Volterra.** Avec un pas de `0,5`, la trajectoire sort du domaine positif au 31e pas : un effectif négatif n'a aucun sens biologique et rend $H$ indéfinie. Avec un pas de `0,1`, elle reste dans le domaine mais la dérive relative de $H$ atteint `1,5e+01`, soit 1 500 %. Aux pas de `0,02` et `0,004`, elle retombe à `9,8e-01` puis `1,6e-01`. L'erreur suit la discrétisation, elle n'est pas une faute de calcul.
- **Le seuil épidémique.** Sous $R_0 = 1$, l'infectieux ne monte jamais. La taille finale n'est pourtant pas nulle : `25` personnes pour $R_0 = 0{,}6$ et `98,6` pour $R_0 = 0{,}9$, sur un million d'habitants. Ces valeurs sont celles que prédit $I_0/(1-R_0)$ — les dix cas initiaux guérissent, mais chacun a contaminé avant de guérir. Un modèle qui annoncerait une flambée sous le seuil serait réfuté par cette seule cellule.

### Autour de 02 : deux voies indépendantes, et l'écart qui reste

Le second carnet ne compare pas un modèle à sa solution exacte : il compare un simulateur à un autre calcul du même objet. D'un côté une file de priorité qui ordonne des dates de guérison et de transmission ; de l'autre un union-find qui fusionne des composantes dans un graphe où chaque arête a été gardée avec la probabilité $T$. Rien de commun entre les deux codes, sinon la définition mathématique de l'épidémie.

L'accord n'est pourtant pas total, et c'est le résultat intéressant. Quand chaque arête transmet indépendamment, les deux voies se suivent à `0,0136` près. Quand les transmissions d'un même sujet partagent son horloge de guérison — le modèle SIR physique — la simulation reste en dessous, de `0,1645` au plus. Le même simulateur, privé de l'horloge partagée, referme l'écart : c'est la corrélation entre les arêtes d'un sujet, et non un défaut de code, qui produit la différence. Un $R_0$ de percolation est donc une borne supérieure de ce que donnera un SIR à durée infectieuse tirée.

Le contre-témoin du carnet porte sur la formule de seuil, pas sur le code. Un anneau 4-régulier, où chaque arête appartient à un triangle, garde exactement les moments de degrés qui fondent la formule — et ne flambe pas au seuil annoncé. La mesure chiffre le mécanisme par la loi $n(1-T)^3$ des points de coupe, et montre qu'à $T = 0{,}90$ la taille finie du réseau suffit à faire réapparaître un grand amas : l'absence de transition ne se voit qu'à la limite thermodynamique.

### Autour de 03 : trois règles, trois juges

Le troisième carnet ne compare pas un modèle à sa solution exacte : il donne à trois règles classiques de la génétique mendélienne trois contrôles qui ne partagent pas leur code.

**Une énumération.** La règle de Mendel est écrite comme un produit de deux formes linéaires, dont la distributivité fournit une règle additive que l'on vérifie sur deux matrices : l'écart maximal mesuré vaut `0,0`. Une énumération indépendante des quatre issues équiprobables rend le même rapport `3,0` entre rouges et blancs.

**Un point fixe.** L'équilibre de Hardy-Weinberg est un point fixe de la génération suivante, retrouvé par la formule de Hardy lui-même ; c'est l'égalité `q² = pr` qui le caractérise, et le carnet la mesure à `0,0441` dans la population qu'il construit.

**Un théorème.** La recombinaison multilocus est confrontée à l'équilibre de Robbins-Geiringer, dont l'hypothèse porte sur le support des croisements : le carnet mesure l'entropie qui monte vers `6 ln 2 = 4,158883`, et le contre-témoin montre ce qu'il advient quand cette hypothèse n'est pas satisfaite — deux locus jamais séparés ne convergent pas vers l'équilibre, mais vers un produit par blocs.

### Ce que les carnets n'établissent pas

Les trois modèles sont déterministes, à population homogène et mélange parfait. Le carnet ne dit rien de la stochasticité des petites populations, de l'hétérogénéité des contacts, ni de la structure d'âge. Il ne dit rien non plus de la validité biologique des paramètres : $R_0 = 2{,}5$ et une durée infectieuse de sept jours sont des choix illustratifs, pas des estimations.

Dynamiques-02 n'établit rien de plus sur les données réelles : son graphe est un modèle de configuration à degrés indépendants, sans structure de communauté, sans distances géographiques et sans corrélation de degrés. Il ne dit pas non plus quelle horloge décrit une infection réelle — le carnet mesure l'écart entre deux choix, il ne tranche pas lequel est le bon.

Dynamiques-03 n'étudie aucune population réelle : toutes ses populations sont des distributions de probabilité de petite taille. La sélection, la mutation et la dérive n'y sont pas simulées, et le théorème de Robbins-Geiringer y est testé sur trois jeux de croisements — ce qui n'est pas une preuve. Ses deux modèles de coupure sont une construction du carnet, non un résultat de la source qu'il cite : seule la règle « une fréquence de séparation se comporte comme une distance » vient de là. Ses critères d'ordre sont en outre jugés sur une seule disposition de six gènes, dont trois serrés : leurs taux décrivent cette disposition, pas les critères en général.

Les exercices ouvrent trois pistes dans chaque feuille. Pour Dynamiques-01 : le schéma du point milieu face à Euler, l'ordre auquel Euler conserve l'invariant de Lotka-Volterra sur une grille fine, et la position du pic infectieux comparée à $N/R_0$. Pour Dynamiques-02 : la bimodalité des tailles finales au voisinage du seuil, le seuil mesuré par dichotomie à deux degrés moyens, et la réparation de l'anneau par des arêtes lointaines. Pour Dynamiques-03 : la génération suivante d'une population qui n'est pas à l'équilibre, la limite d'une recombinaison qui n'échange qu'un seul locus, et la relation d'entre sur un chromosome.

## Installation — pratique, tous niveaux

Les trois carnets tournent sur le noyau `python3`, sans GPU. Dynamiques-01 est déterministe sans graine ; Dynamiques-02 et Dynamiques-03 fixent leurs graines et rejouent donc leurs nombres à l'identique, d'une exécution à l'autre.

```bash
python -m pip install jupyterlab ipykernel numpy scipy matplotlib
jupyter lab MyIA.AI.Notebooks/SciencesCalcul/Biologie/Dynamiques/Dynamiques-01-Populations-et-Epidemies-Python.ipynb
jupyter lab MyIA.AI.Notebooks/SciencesCalcul/Biologie/Dynamiques/Dynamiques-02-Epidemies-sur-Reseau-Python.ipynb
jupyter lab MyIA.AI.Notebooks/SciencesCalcul/Biologie/Dynamiques/Dynamiques-03-Mendel-Sturtevant-Cartes-Geniques-Python.ipynb
```

L'environnement commun aux sous-séries est décrit dans la section « Installation » de [Bio & Médecine](../README.md).

## Pour aller plus loin — Recherche

**Extensions prévues.** La simulation stochastique de Gillespie, dont la moyenne doit retrouver l'équation déterministe quand le volume croît. L'inférence des paramètres d'un modèle mécaniste, avec l'inférence bayésienne de [Probas/PyMC](../../../Probas/PyMC/README.md).

**Questions ouvertes.** À quel volume la moyenne de Gillespie se confond-elle avec la solution déterministe, et à quel volume en diverge-t-elle qualitativement ? Quelle expression donne la taille finale d'un SIR dont les transmissions partagent une horloge, là où la percolation n'en donne qu'une borne ? Que devient le seuil quand les degrés sont corrélés, comme dans un réseau social réel ? Dynamiques-03 en pose de son côté : jusqu'où l'ordre d'un chromosome se laisse-t-il reconstruire quand les fréquences de séparation ne sont plus additives, et que reste-t-il d'un chromosome quand deux de ses gènes ne sont jamais séparés ?

**Ponts.** [Physique/Numerique](../../Physique/Numerique/README.md) mesure ce qu'un schéma fait à une équation de conservation ; les mêmes questions d'ordre et de stabilité reviennent ici. [GameTheory/Dynamics](../../../GameTheory/Dynamics/README.md) porte la dynamique des réplicateurs, qui est la mécanique de sélection de l'évolution. [Search](../../../Search/README.md) fournit les parcours sur graphe dont Dynamiques-02 emploie une variante minimale.

## Ressources — tous niveaux

- Modèles et contrôles : croissance logistique, Lotka-Volterra, SIR homogène (Dynamiques-01) ; SIR sur graphe de contacts et percolation de liens (Dynamiques-02) ; règle de Mendel, équilibre de Hardy-Weinberg, recombinaison multilocus et carte génétique (Dynamiques-03). Aucune donnée externe ; toutes les valeurs sont simulées à paramètres connus.
- [Bio & Médecine](../README.md) : présentation de la série, contrat de méthode, plis à venir.
- [Catalogue du dépôt](../../../../COURSE_CATALOG.generated.md) : inventaire exhaustif avec noyaux et statuts.

[↑ Bio & Médecine](../README.md) · [Catalogue du dépôt](../../../../COURSE_CATALOG.generated.md)
