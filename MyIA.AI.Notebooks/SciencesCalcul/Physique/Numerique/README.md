# Numérique — où va l’onde, que devient sa forme ?

[↑ Physique](../README.md)

Une impulsion traverse un domaine périodique. À l’arrivée, son centre est exactement où on l’attend à la précision affichée. L’aire sous la courbe a à peine changé. Pourtant, le sommet a perdu plus d’un cinquième de sa hauteur. Comment un calcul peut-il réussir les deux premiers tests et manquer le troisième ?

Pour le comprendre, on part de l’équation de Burgers. Dans chaque cellule d’une grille, on tient le compte de ce qui entre et de ce qui sort. Cette comptabilité donne une prise sur la vitesse d’un choc. On apprend ensuite à mesurer la déformation du profil avant de retrouver l’impulsion dans les équations de Maxwell, cette fois avec un solveur écrit en C.

Le parcours s’adresse aux étudiants qui connaissent les dérivées partielles, l’intégration et les bases de Python ou de C#. Quelques notions sur les systèmes hyperboliques linéaires aideront pour Maxwell. Le second carnet fournit le programme C qui pilote le calcul.

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture). Le tableau propose le chemin le plus court. Les approfondissements reviennent sur les expériences.

- **Vous découvrez** les volumes finis en suivant le [parcours principal](#parcours-principal--licence) du choc de Burgers à l’onde électromagnétique.
- **Vous creusez un palier** en revenant [autour de 01](#autour-de-01--mesurer-la-vitesse-du-choc) pour voir dans quels cas un schéma d’ordre deux apporte un gain.
- **Vous cherchez la recherche en cours** dans [Pour aller plus loin](#pour-aller-plus-loin--recherche), à la jonction entre la preuve mathématique et le programme exécuté.

## Parcours principal — Licence

| # | Notebook | Ce qu'on y apprend | Public | Pour approfondir |
|---|---|---|---|---|
| 01 | Burgers et volumes finis · [Python](Numerique-01-Burgers-Volumes-Finis-Python.ipynb) · [C#](Numerique-01-Burgers-Volumes-Finis-CSharp.ipynb) · [Rust](Numerique-01-Burgers-Volumes-Finis-Rust.ipynb) | Prédire la vitesse d’un choc par un bilan de flux. Comparer les schémas de Godunov et de Rusanov sur un choc et une raréfaction. | Licence | [01b en Python](Numerique-01b-Schemas-Ordre-Deux-MUSCL-Richtmyer-Python.ipynb) · [01b en C#](Numerique-01b-Schemas-Ordre-Deux-MUSCL-Richtmyer-CSharp.ipynb) · [01b en Rust](Numerique-01b-Schemas-Ordre-Deux-MUSCL-Richtmyer-Rust.ipynb) |
| 02 | Maxwell relativiste · [C piloté par Python](Numerique-02-Maxwell-Relativiste-Volumes-Finis-C-Python.ipynb) | Suivre une impulsion en espace-temps plat. Mesurer séparément le déplacement, la conservation et la diffusion numérique. | Licence avancée ; lire du C aide | [La phase de l’onde](#autour-de-02--suivre-une-impulsion-sur-un-cercle) |

## Approfondissements — Licence avancée

### Autour de 01 — Mesurer la vitesse du choc

Dans l’équation de Burgers, chaque valeur de $u$ se propage à sa propre vitesse. Si l’état de gauche est plus rapide que celui de droite, les caractéristiques se rencontrent. Une fois le choc formé, le bilan de flux de part et d’autre du saut fixe sa vitesse. C’est la condition de Rankine–Hugoniot.

$$s(u_L-u_R)=f(u_L)-f(u_R)$$

Pour le flux $f(u)=u^2/2$, on obtient la vitesse moyenne des deux états, $s=(u_L+u_R)/2$. Le premier test, de 1 à 0, donne 0,5 par calcul direct. La simulation ci-dessous passe de 1,2 à 0,4. Le choc part de l’origine à la vitesse 0,8. Cherchez donc le saut à l’abscisse 0,4 au temps 0,5.

![À t = 0,5, les profils de Godunov et de Rusanov passent de 1,2 à 0,4 au voisinage de x = 0,4.](assets/readme/choc.png)

Après 89 pas, l’erreur en norme $L^1$, qui cumule les écarts absolus sur le domaine, vaut 0,004156 pour Godunov et 0,005131 pour Rusanov. Si $N$ désigne le nombre de cellules, les essais de $N=100$ à $N=1\,600$ donnent pour les deux schémas un ordre mesuré de 0,99. Diviser la largeur d’une cellule par deux divise donc à peu près l’erreur par deux. Les deux schémas avancent sous une condition CFL et se comparent à la solution exacte du problème de Riemann.

Inversez les états. Les caractéristiques s’écartent et la solution s’ouvre en éventail. Sur cette raréfaction, les ordres mesurés tombent à 0,75 et 0,79. La perte se retrouve jusque dans la partie linéaire de l’éventail. Pour explorer une autre facette du choc, un exercice propose d’en mesurer la largeur en nombre de cellules.

#### 01b — Quand l’ordre deux devient visible

Le prolongement [en Python](Numerique-01b-Schemas-Ordre-Deux-MUSCL-Richtmyer-Python.ipynb) et [en C#](Numerique-01b-Schemas-Ordre-Deux-MUSCL-Richtmyer-CSharp.ipynb) suppose 01 lu. Il ajoute à Godunov deux schémas d’ordre deux, MUSCL-Hancock avec le limiteur `minmod` et Richtmyer.

Que compare-t-on dans une cellule traversée par le choc ? Le solveur en conserve une moyenne. Prendre pour référence la valeur exacte au centre ferait disparaître toute une partie de la cellule. Le carnet calcule donc les moyennes exactes à l’aide d’une primitive et contrôle le bilan de masse en tenant compte des flux aux bords. Une primitive volontairement fausse produit le défaut prévu de −0,04. On vérifie ensuite que la mesure sait produire un ordre : l’étalon est l’advection linéaire, d’ordre théorique 1 pour le schéma amont et 2 pour les deux autres.

**Sur le choc**, les trois ordres restent proches de un. La variation totale, somme des écarts absolus entre voisins, révèle ce que cette pente cache. Pour MUSCL, elle reste à 0,8 sur les grilles essayées. Pour Richtmyer, elle dépasse sa valeur initiale et le profil oscille au-delà du maximum exact.

**Dans la raréfaction**, avec un nombre de Courant de 0,4, les ordres de MUSCL et de Richtmyer valent 0,988 et 0,980. Même en limitant la mesure à l’intérieur de l’éventail, on obtient 0,980 et 0,967. Où trouver alors une solution assez régulière ?

![À t = 0,15, pour N = 400, les profils de Godunov, MUSCL et Richtmyer suivent de près la référence lisse de Burgers.](assets/readme/ordre.png)

**Avant la formation du choc**, la solution issue d’une sinusoïde fournit ce cas. À $t=0{,}15$, les tracés se confondent presque. Le raffinement de la grille les départage. Les ordres mesurés sont de 0,989 pour Godunov, 1,901 pour MUSCL et 1,998 pour Richtmyer. La référence elle-même est calculée par point fixe. Au temps théorique de formation du choc $t_*=1/\pi$, le résidu de cette itération atteint environ 0,0384 : le point fixe refuse de servir au-delà. Le carnet 01 mesure ce temps directement sur les caractéristiques, avec un écart relatif de $1{,}64\times10^{-6}$ à la prédiction. Un exercice invite à mesurer le coût de la convergence à l’approche de cet instant.

### Autour de 02 — Suivre une impulsion sur un cercle

Revenons à l’impulsion du début sur un domaine périodique à une dimension. On choisit $D_y=cB_z$ pour isoler l’onde qui se propage vers la droite. Pour $N=128$, après 103 pas, le déplacement mesuré égale le déplacement attendu à la précision affichée : le centre de l’impulsion est où on l’attend. La vitesse mesurée vaut 1 et l’écart maximal à cette relation s’affiche à zéro. L’intégrale de $D_y$ varie d’environ $10^{-13}$. Regardez maintenant le sommet.

![Pour N = 128, l’impulsion numérique de Maxwell est plus large et plus basse que l’impulsion exacte au même instant.](assets/readme/champ.png)

Son amplitude tombe de 1 à 0,783298 : le sommet a perdu plus d’un cinquième de sa hauteur. Le profil s’étale sous l’effet de la diffusion numérique. Quand on affine le maillage de $N=64$ à $N=1\,024$, le maximum remonte de 0,659254 à 0,963009. Chaque grille est comparée à la translation exacte au temps effectivement atteint. Les ordres locaux en norme $L^1$ progressent de 0,745 à 0,948, avec une pente ajustée de 0,8611 sur l’ensemble.

Pour comprendre le rôle du flux de Lax–Friedrichs, examinez le calcul des vitesses avec un décalage $\beta_x=0{,}3$. Les vitesses caractéristiques sont −1,3 et 0,7. Le flux utilise les bornes symétriques −1,3 et 1,3. Les vitesses d’onde du schéma valent $\pm(\alpha c+\lvert\beta_x\rvert)$, quel que soit le sens réel de propagation. Le terme de diffusion du flux de Lax–Friedrichs, proportionnel à $\lambda=\alpha c+\lvert\beta_x\rvert$, est présent même quand $\lambda$ est la vitesse exacte, et il augmente avec $\lvert\beta_x\rvert$. L’onde droite subit ainsi la dissipation associée à la plus grande vitesse en valeur absolue.

Il reste un piège de mesure. Inverser le signe de $B_z$ fait bien partir l’onde vers la gauche à la vitesse −1. Mais en laissant l’onde **droite** parcourir plus d’un demi-tour, on lit aussi une vitesse négative, proche de −0,249. Sur un cercle de longueur un, avancer de 0,801 et reculer de 0,199 conduit au même endroit. L’exercice final demande comment lever cette ambiguïté en suivant la phase au fil du temps.

### Exercices des carnets

Numérique-01 et Numérique-02 portent une section « Vérifiez votre compréhension », et Numérique-01b place ses exercices au fil des parties. Chaque squelette s’exécute sans erreur et imprime un message d’attente.

- **Numérique-01** : Lax-Wendroff sur l’advection linéaire, un solveur de Riemann pour le flux $f(u)=u^3/3$, la largeur du choc de Godunov, la décroissance de l’entropie discrète.
- **Numérique-01b** : un limiteur plus raide que `minmod`, la variation totale de Richtmyer en fonction du CFL, le coût du point fixe quand $t$ approche $t^*$.
- **Numérique-02** : la limite de Courant du schéma, la sous-résolution de l’impulsion à $N=64$, la mesure de vitesse quand le déphasage dépasse un demi-tour.

## Installation — tous niveaux

Depuis la racine du dépôt, dans un environnement Python dédié, ouvrez le premier carnet avec le noyau `python3`. NumPy et Matplotlib suffisent pour Burgers et son approfondissement.

```bash
python -m pip install jupyterlab ipykernel numpy matplotlib
jupyter lab MyIA.AI.Notebooks/SciencesCalcul/Physique/Numerique/Numerique-01-Burgers-Volumes-Finis-Python.ipynb
```

Pour les deux jumeaux de Burgers, installez le SDK .NET et enregistrez une fois le noyau `.net-csharp`. Les carnets emploient la bibliothèque de base, sans paquet NuGet ni accès réseau, et contrôlent par des assertions les écarts aux références choisies. Le jumeau de 01 y remplace les figures par des sorties texte.

```bash
dotnet tool install --global Microsoft.dotnet-interactive
dotnet interactive jupyter install
jupyter lab MyIA.AI.Notebooks/SciencesCalcul/Physique/Numerique/Numerique-01-Burgers-Volumes-Finis-CSharp.ipynb
```

Maxwell demande en plus un accès réseau et un compilateur C. Le carnet recherche `cc`, `gcc` ou `clang`, puis GCC sous WSL Ubuntu sur Windows. Il télécharge une révision précise du fichier C, vérifie son empreinte SHA-256 et compile dans un répertoire temporaire le pilote avec la source intacte. Le chemin du répertoire est indiqué pendant l’exécution. Sans compilateur, le carnet s’arrête sur une erreur explicite.

Les carnets Python sont déterministes : aucune graine, chaque exécution rejoue les mêmes nombres. L’environnement commun aux sous-séries est décrit dans la section « Installation » de [Physique](../README.md).

## Pour aller plus loin — Recherche

**Que faudrait-il démontrer ?** Pour Burgers, la solution continue, la mise à jour des moyennes de cellule et le programme en arithmétique flottante posent trois problèmes distincts. La dernière partie de 01 propose de classer les résultats selon l’objet auquel ils s’appliquent. On peut reprendre cet examen en demandant à quelles conditions le schéma discret sélectionne la solution qui satisfait la condition d’entropie.

**Quel code couvre la preuve ?** Le dépôt de Maxwell contient des résultats formalisés en Lean et fournit aussi des noyaux C. L’[analyse de la portée des preuves](../../../../docs/reference/gorard-lanyonai-etape3.md) expose le lien qui resterait à établir entre la transcription mathématique et le programme compilé. Les mesures portent sur le pilote et les noyaux en dimension un, sur une tranche plate. Le cas d’un espace-temps courbe reste à étudier.

[Jauge-01](../Jauge/Jauge-01-Theoreme-Noether-Python.ipynb) revient à l’origine des lois de conservation. [Intégrales](../Integrales/README.md) montre comment choisir un angle qui révèle une erreur de paramétrisation.

## Ressources — tous niveaux

- [Fichier C de Maxwell dans la révision utilisée par le carnet](https://github.com/lanyonai/GeneralRelativisticMaxwell/blob/b13da44d9e93e9f3c8dbdab48590fc2e08a8bff3/implementations/gr_maxwell_1d.c), sous licence MIT.
- [Provenance des figures](assets/readme/MANIFEST.md).

[↑ Physique](../README.md) · [Catalogue du dépôt](../../../../COURSE_CATALOG.generated.md)
