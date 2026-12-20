# Rendu 3D — que sait-on d'une scène quand on sait en produire une image ?

[← Parcours GenAI](../README.md) · [Première expérience](Gen3D-01-NeRF-Depuis-Zero-Python.ipynb) · [Installation](#installation--tous-niveaux)

Une planète orangée, un anneau pâle qui passe devant elle et disparaît derrière le globe. Faites tourner la caméra de quelques degrés. Pour dessiner la nouvelle image, il faut décider quelle partie de l'anneau réapparaît. Pour retirer l'anneau, il faut encore savoir où il se trouve dans la représentation apprise. Et pour faire rebondir un projectile sur la planète, où placer la surface de contact ?

La série reprend la même scène sous plusieurs formes. Un réseau apprend la lumière et la densité le long des rayons. Un nuage de gaussiennes donne prise sur les éléments de l'image. Une grille de voxels permet de demander quelles cellules de l'espace sont pleines. Le détour par les cartes de terrain donne à cette dernière question une portée concrète. Au-dessus d'une maison, l'altitude que l'on lit est-elle celle du toit ou celle du sol ?

Pour construire les modèles, il est utile de savoir multiplier des matrices, suivre une dérivée et lire un programme Python avec des tenseurs. Le parcours de terrain, accessible avec des tableaux NumPy, se lit indépendamment. Les sorties enregistrées permettent de comparer les expériences sans disposer de tous les moteurs de rendu.

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture). Les numéros repèrent les carnets. Le rang 06 est une lecture de code. Les renvois permettent de suivre une représentation d'une expérience à l'autre.

- **Découvrir** — suivez la planète de 01 à 03, puis cherchez dans 06 ce qui arrête réellement un projectile.
- **Approfondir** — poursuivez le rendu par 04, 05 et 08, la génération de volumes par 07, 12 et 13, ou la cartographie par 09 à 11.
- **Chercher** — comparez une image, une coupe et une mesure indépendante avant d'attribuer une géométrie au modèle.

## Parcours principal — Licence

| # | Notebook | Ce qu'on y apprend | Public | Pour approfondir |
|---|---|---|---|---|
| 01 | [Un champ de radiance à partir des images](Gen3D-01-NeRF-Depuis-Zero-Python.ipynb) | Former un pixel à partir des densités et des couleurs rencontrées sur un rayon. | Réseaux de neurones | [Coupes de densité](#autour-de-01) |
| 02 | [Mettre NeRF à l'épreuve](Gen3D-02-NeRF-Critique-Python.ipynb) | Faire varier l'encodage, les poses, l'échelle et le nombre de points par rayon. | Expérimentation | [Le rôle de la scène](#autour-de-02) |
| 03 | [Projeter des gaussiennes](Gen3D-03-Gaussian-Splats-Concepts-Python.ipynb) | Passer d'un ellipsoïde à une ellipse et composer des couches dans l'ordre des profondeurs. | Géométrie | [Retirer l'anneau](#autour-de-03) |
| 04 | [Entraîner un nuage avec gsplat](Gen3D-04-3DGS-From-Scratch-with-gsplat-Python.ipynb) | Accorder les conventions des caméras et mesurer le rendu sous un angle inédit. | Calcul sur GPU | [Les nouvelles vues](#autour-de-04) |
| 05 | [Régler l'entraînement](Gen3D-05-3DGS-Optimization-Tradeoffs-Python.ipynb) | Comparer un nuage fixe à un nuage qui se densifie. | Optimisation | [Le budget](#autour-de-05) |
| 06 | [Lecture guidée d'une scène interactive](3D-06-Spark-Interactive-Demo.md) | Distinguer les primitives affichées de celles que consulte le moteur physique. | Développement 3D | [Les collisions](#autour-de-06) |
| 07 | [Générer des voxels à plusieurs échelles](Gen3D-07-Flow-Matching-Voxel-Joint-Python.ipynb) | Déterminer ce que les détails locaux peuvent apprendre aux niveaux grossiers. | Modèles génératifs | [Les décisions conjointes](#autour-de-07) |
| 08 | [Rendu analytique et champ appris](Gen3D-08-Rendu-Analytique-vs-Radiance-Field-Python.ipynb) | Calculer les intersections puis tenter de retrouver la pose de la caméra. | Calcul différentiable | [Les contours](#autour-de-08) |
| 09 | [Du toit au terrain nu](Gen3D-09-Photogrammetrie-MNT-Python.ipynb) | Masquer des objets, interpoler les altitudes et contrôler l'erreur. | Cartographie | [Le terrain synthétique](#autour-de-09) |
| 10 | [Relief et niveaux de détail](Gen3D-10-SIG-3D-Tiles-Python.ipynb) | Superposer les couches d'une carte et comparer des grilles d'affichage. | Géomatique | [Le profil](#autour-de-10) |
| 11 | [Qualifier un modèle de terrain](Gen3D-11-Qualifier-un-MNT-SIG-Python.ipynb) | Examiner ce que les métadonnées permettent de dire de la précision. | Géomatique | [Les données requises](#autour-de-11) |
| 12 | [Pertes et voxels rares](Gen3D-12-Perte-Equilibree-Voxel-Python.ipynb) | Comprendre comment une petite perte peut accompagner une grille vide. | Apprentissage statistique | [La coque](#autour-de-12) |
| 13 | [Une grille de 64³ cellules](Gen3D-13-Jouet-64-Voxels-GPU-Python.ipynb) | Séparer l'effet de la fonction de perte de celui du décodage. | Calcul sur GPU | [Le volume produit](#autour-de-13) |

## Approfondissements — Licence avancée

### Autour de 01

Pour chaque pixel, le champ de radiance neuronal (*NeRF*) reçoit des positions échantillonnées sur le rayon issu de la caméra et une direction de vue. À chaque pas, la densité détermine combien de lumière du fond pourra encore nous parvenir. On additionne ainsi les contributions colorées du premier plan vers l'arrière-plan. Le réseau apprend à partir de vues dont les poses sont connues.

Sur la planète synthétique, l'erreur quadratique moyenne de la vue de test passe de 0,07840 à 0,00764 en mille itérations. Le rapport signal sur bruit de crête (PSNR), qui augmente lorsque cette erreur diminue, passe de 11,06 à 21,17 dB. À quoi ressemble alors l'intérieur de la planète ?

![La planète est compacte dans les coupes de référence et plus diffuse dans le champ appris. Les échelles de densité diffèrent.](assets/readme/densite.png)

Lisez les barres de couleur avant de comparer les teintes. La scène de référence atteint une densité de 60. À droite, l'échelle s'arrête en dessous de 4. La silhouette se reconnaît déjà dans une distribution de matière très différente. Une deuxième expérience réserve une vue de la scène Lego pour vérifier ce que l'apprentissage restitue d'un assemblage plus détaillé.

### Autour de 02

Les [caractéristiques de Fourier](../../ML/DataScienceWithAgents/03-Deep-Learning/3.4d-Fourier-Features-Biais-Spectral-Python.ipynb) fournissent au réseau plusieurs échelles de variation des coordonnées. Retirez-les et regardez le classement s'inverser d'une scène à l'autre. Sur la planète, au bout de mille itérations, le réseau sans cet encodage obtient 21,25 dB contre 19,30 avec dix bandes. Sur Lego, à trois mille itérations, les scores respectifs sont de 20,12 et 22,49 dB.

Le carnet fait aussi varier la pose estimée, le grossissement et le nombre de points par rayon. Sur le banc enregistré, passer de 8 à 256 échantillons fait passer le temps de rendu de 6 à 213,9 ms. Où placeriez-vous le dernier échantillon si vous disposiez d'un temps fixe par image ?

### Autour de 03

Partons maintenant des objets. Chaque gaussienne possède une position, une étendue et une orientation. Sa projection couvre une ellipse sur l'écran. Dans la zone où deux ellipses se recouvrent, celle qui est devant atténue la contribution de l'autre. Intervertir leur ordre modifie donc la couleur visible.

![La planète garde son centre orangé après retrait de 238 gaussiennes. Quelques traces de l'anneau restent visibles.](assets/readme/anneau.png)

Dans le nuage optimisé, une sélection spatiale suffit à retirer l'essentiel de l'anneau sans réentraîner le modèle. Examinez les traces laissées autour du globe. La frontière entre les éléments d'une scène reste à choisir, même quand les primitives sont accessibles individuellement.

### Autour de 04

Un premier rendu noir donne une bonne raison de vérifier le changement de repère entre les conventions de caméra OpenGL et OpenCV. Une fois les repères accordés, le carnet compare sur 600 gaussiennes le calcul écrit à la main et le moteur `gsplat`. Les temps relevés sur ce banc sont de 48,5 et 0,81 ms. Le prototype sur processeur du rang 03 avait son propre coût. Il faut préciser l'implémentation et le matériel pour interpréter le gain.

Revenez ensuite à la caméra. Les vues d'entraînement obtiennent entre 28,38 et 29,82 dB. Les deux vues inédites tombent à 16,62 et 18,12 dB. Une rotation suffit à révéler ce que dissimulait une image familière.

### Autour de 05

Où faut-il ajouter des gaussiennes ? Dupliquer une primitive ou la scinder donne au modèle davantage de liberté dans les régions difficiles. Sur le court entraînement du carnet, le nuage qui finit à 1 145 primitives obtient une perte de 0,0111. Le nuage fixe de 1 200 atteint 0,0087. Avant d'en tirer une règle, alignez les effectifs finaux et prolongez l'entraînement. Le carnet réinitialise également les logits d'opacité à −1,5, ce qui ramène l'opacité autour de 0,18. Comparez le moment où ce réglage agit à celui où les vitesses d'apprentissage et la taille minimale des primitives influent sur le résultat.

### Autour de 06

Dans l'application étudiée par le [guide Spark](3D-06-Spark-Interactive-Demo.md), les gaussiennes dessinent le décor. Un maillage invisible fournit les triangles de collision. Suivez un projectile entre deux images. La simulation avance à pas fixe, tandis que le rendu trie les éléments selon la vue courante. On peut ainsi expliquer pourquoi une retouche du décor visible laisse parfois intact l'obstacle rencontré par le joueur.

### Autour de 07

Pour fabriquer une forme nouvelle, le carnet dispose des cellules sur des grilles de 4³, 8³ puis 16³ voxels. Dans une génération strictement séquentielle, le niveau grossier se décide avant que les détails existent. Le *flow matching* discret conjoint laisse certains détails se préciser alors que des décisions grossières restent ouvertes.

Dans la trace, 63,4 % de ces décisions disposent alors d'indices fins dans leur voisinage, contre aucune dans le parcours séquentiel. Les formes sont-elles plus fidèles pour autant ? L'intersection divisée par l'union des volumes occupés (IoU) vaut 0,377 pour le meilleur appariement conjoint et 0,413 pour le séquentiel. Le petit générateur a accès à davantage d'information. Il reste à comprendre comment la lui faire exploiter. Les rangs 12 et 13 isolent une difficulté particulière, la rareté des cellules pleines.

### Autour de 08

Si la géométrie est connue, on peut écrire les intersections à calculer. Le carnet relie points, directions et rayons par une représentation projective à l'aide de spineurs et de twisteurs. Il vérifie les relations d'incidence numériquement, puis confronte le résultat à une référence discrétisée. Écarter à l'avance des intersections candidates semble économique. Dans cette implémentation, le calcul sur des tableaux denses reste en place, le rendu ralentit et 15 pixels sur 6 400 diffèrent au seuil retenu.

Inversons le problème. Partant d'une image, peut-on retrouver la position de la caméra en descendant le gradient de l'erreur ? Avec une frontière qui tranche entre le dedans et le dehors, le déplacement d'un contour se transmet mal au gradient. La position estimée s'éloigne de la cible. Quand le carnet lisse la densité et régénère aussi l'image de référence avec cette densité, l'erreur de position passe de 0,5244 à 0,1136. Gardez à l'esprit que l'observation a changé avec le moteur.

### Autour de 09

Un modèle numérique de surface (MNS) porte les toits et la végétation. Un modèle numérique de terrain (MNT) cherche l'altitude du sol. Le carnet construit les deux sur une scène synthétique où l'on connaît les objets à masquer. Il comble les trous par interpolation, puis compare les hauteurs estimées à des hauteurs connues. L'erreur quadratique moyenne sous racine atteint 0,355 m sur 40 contrôles hors objets. Que sait-on alors de l'erreur sous un toit, là où le terrain est justement caché ?

### Autour de 10

Le système d'information géographique (SIG) superpose une grille d'altitudes, une image et des emprises vectorielles dans un repère commun. Extrayez un profil avant de réduire le niveau de détail. En prenant un sommet sur seize dans chaque direction, la grille passe de 14 400 à 64 sommets. Quel accident du relief pourrait rester entre deux sommets ?

La distinction entre une image de carte à la demande (WMS), des tuiles d'images (WMTS) et des données spatiales organisées en 3D Tiles prend ici son sens. Les essais portent sur des grilles locales. Pour mesurer la latence d'un service, il faudrait encore interroger ce service.

### Autour de 11

Avant d'attribuer une altitude à une parcelle réelle, il faut retrouver l'emprise du raster, son système de coordonnées, sa référence verticale, sa résolution et ses valeurs manquantes. La sortie enregistrée signale l'absence des fichiers de terrain et de surface. On peut suivre la procédure de qualification, mais aucun verdict sur la précision d'un site réel ne découle de cet essai. Même un repère horizontal identifié laisserait à vérifier les altitudes sur des points de contrôle.

### Autour de 12

Sur une grille de 16³ cellules, une coque mince laisse presque tout l'espace vide. Le carnet ajoute du bruit au signal. Pour la première forme, 283 voxels de la coque valent 1 et 189 autres valent 0,3. La somme atteint 339,7, d'où le 339 affiché après conversion en entier. Une fois la cible définie par le seuil de 0,5, seules les 283 voxels de la coque restent occupées.

![Coupe de la coque de référence et cartes de probabilité obtenues avec les pertes standard, pondérée et focale.](assets/readme/voxels.png)

Les plages orangées montrent les probabilités avant seuillage. Les nombres dans les titres portent sur le volume entier. Au seuil de 0,5, la perte standard et la perte focale donnent une grille vide. Une pondération plus forte des cellules pleines en fait apparaître 914, avec une IoU de 0,148 sur cette forme d'entraînement. On peut donc sortir du vide tout en manquant une bonne partie de la géométrie.

### Autour de 13

À l'échelle 64³, un octet suffit pour décrire lesquelles des huit cellules filles sont occupées. Le carnet garde le même perceptron et fait varier la perte puis la manière de choisir ces octets. En prenant systématiquement la classe la plus probable, la perte standard donne encore un volume vide. Avec la pondération, on obtient en moyenne 9 249 voxels occupés et une IoU de 0,0124. Pour chaque volume produit, le carnet retient la meilleure correspondance parmi les 144 formes d'entraînement avant de faire la moyenne des scores. Ces formes comptent en moyenne 2 205 voxels occupés. Avec la perte focale et un tirage selon les probabilités, on en obtient 1 352. S'approcher du bon volume ne dit toujours pas où se trouve la matière.

## Installation — tous niveaux

- **Champs et volumes.** Prévoyez Jupyter, NumPy, Matplotlib et PyTorch. Les rangs 01 et 02 peuvent utiliser CUDA et récupèrent au premier usage le jeu `tiny_nerf_data.npz` pour la scène Lego. Le prototype 03, le générateur 07, le rendu 08 et l'étude 12 se lisent sur processeur. Prévoyez aussi SciPy pour 07 et 13.
- **Rendu accéléré.** Les rangs 04 et 05 utilisent le noyau `gsplat310` avec CUDA. Les sorties de référence indiquent Python 3.10, PyTorch 2.4.1 avec CUDA 12.4 et `gsplat` 1.5.3. Les réductions parallèles peuvent modifier légèrement les trajectoires. Le rang 06 est un document à lire.
- **Cartographie.** Les rangs 09 et 10 fabriquent leurs données localement. Prévoyez Pillow pour les images. Rasterio est facultatif pour l'export du rang 09. Le rang 11 demande Rasterio et les rasters locaux à inspecter. Vérifiez le système de coordonnées avant tout export géoréférencé.
- **Volumes sur GPU.** La mesure du rang 13 a été faite sous CUDA. Le code sélectionne le processeur si CUDA manque. Les temps de la trace concernent la carte utilisée lors de cette exécution.

## Pour aller plus loin — Recherche

Reprenons l'anneau. Choisissez une vue où il passe devant le globe et une autre où il en est presque entièrement séparé. Réservez ces deux images avant l'entraînement. Pour chaque représentation, comparez l'erreur sur la planète, sur l'anneau et sur le fond, puis examinez une coupe de densité. Un fond noir étendu peut peser lourd dans une moyenne par pixel alors que la jonction entre la sphère et l'anneau occupe très peu de place.

Que faudrait-il observer pour accepter le modèle comme géométrie de collision ? Une expérience possible consiste à lancer les mêmes rayons vers la scène analytique et vers une surface extraite de la reconstruction. Mesurez séparément les contacts manqués et l'erreur de profondeur sur les contacts retrouvés. Vous disposerez alors d'un critère lié au geste que l'image devait permettre.

## Ressources — tous niveaux

- [NeRF](https://arxiv.org/abs/2003.08934) et [Fourier Features](https://arxiv.org/abs/2006.10739) — relier la synthèse de vues au choix des coordonnées fournies au réseau.
- [Mip-NeRF](https://arxiv.org/abs/2103.13415) et [Instant-NGP](https://arxiv.org/abs/2201.05989) — examiner l'effet de l'échelle d'observation et du coût d'encodage.
- [3D Gaussian Splatting](https://arxiv.org/abs/2308.04079) et [gsplat](https://docs.gsplat.studio/) — passer des primitives projetées au moteur utilisé dans les expériences.
- [JoVox](https://arxiv.org/abs/2611.10690) — situer l'expérience de génération conjointe dans une architecture de plus grande capacité.
- [Provenance des figures](assets/readme/MANIFEST.md) — retrouver les sorties des rangs 01, 03 et 12.
