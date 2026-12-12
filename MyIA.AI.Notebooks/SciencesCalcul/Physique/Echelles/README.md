# Échelles — de la longueur de Planck à l'univers observable

Sous-série Physique de la collection [MyIA.AI.Notebooks](../../../README.md), ouverte par
l'issue de distillation #31610. Le fil « échelles » part d'un site de vulgarisation qui publie
une échelle des longueurs en 64 fiches — de la longueur de Planck aux scénarios de multivers —
et la confronte à des constantes nommées et sourcées. Le patron est strict : **ce que le
carnet recalcule est mesuré, ce que le site affiche est cité, ce que le site ne prouve pas est
listé**, et chaque grandeur recalculée est confrontée à une grandeur de même nature. Aucune phrase, aucune image et aucun visuel du site ne sont repris : le site ne
déclare aucune licence d'usage, la copie du paquet de données est archivée au gisement, et
seuls les faits sont repris.

## Comment lire ce README — trois vitesses

Le principe [« Choisir sa vitesse de lecture »](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture)
distingue parcours principal, approfondissements et prolongements.

- **Vous découvrez** : [Échelles-01](Echelles-01-Echelle-Longueurs-Planck-Univers-Observable-Python.ipynb)
  se lit d'un bout à l'autre ; chaque exemple guidé tient un fait, chaque exercice non résolu
  est placé à côté de l'exemple qui le prépare.
- **Vous creusez un point** : la section « Approfondissements » indique ce que chaque carnet
  ajoute — le compte des positions symboliques, le contraste des niveaux de preuve, et le
  témoin négatif.
- **Vous préparez une distillation** : le carnet est écrit pour être audité ; la section
  « Sources » dit d'où viennent chaque constante, et le carnet dit lui-même où il s'appuie
  sur une grandeur non sourcée.

## Parcours principal — ce que chaque carnet établit

| Carnet | Ce qu'on y apprend | Outils |
|---|---|---|
| [Échelles-01 — L'échelle des longueurs, de Planck à l'univers observable](Echelles-01-Echelle-Longueurs-Planck-Univers-Observable-Python.ipynb) | Recalculer la longueur de Planck, la distance comobile à l'univers observable, la circonférence terrestre et le diamètre du proton à partir de constantes sourcées (PDG 2020, UAI 2015) ; mesurer l'écart entre ces valeurs et celles du site, en confrontant toujours des grandeurs de même nature ; compter les positions symboliques de l'axe et leur répartition par partie ; confronter le niveau de preuve affiché à une source indépendante. | Python, numpy, matplotlib |

## Approfondissements — ce que le carnet ajoute

### L'axe du site, recompté plutôt que narrated

Le site place 64 fiches entre $10^{-35}$ m et $10^{+41}$ m. Le carnet en tire trois lectures,
toutes comptées et non estimées : $18$ positions sont **symboliques** — la fiche marque une
sortie de l'échelle, pas une taille — et $46$ portent une **taille mesurée**. Ces 18 positions
ne sont pas toutes dans la partie III (« Stepping Back ») : 4 sont en partie I, 3 en partie II
et 11 en partie III. Le carnet trace l'axe decade par decade, en texte et en figure, avec le
seuil de $26{,}9$ — la position de la fiche « univers observable » — qui sépare les deux
régimes.

### Le niveau de preuve, avec ce qu'il ne dit pas

Le site range ses fiches sur quatre niveaux, du fait établi à la spéculation. Le carnet reprend
cette répartition (34, 8, 14 et 8 fiches) et en examine un cas : la loi de Hubble est rangée
« établi », alors que le PDG 2020 enregistre une tension non résolue de $4{,}4$ à $5{,}3\,\sigma$
entre Planck 2018 et SH0ES. Le libellé du site n'est pas repris comme jugement ; il est
confronté à la source, et l'écart est nommé.

### Le témoin négatif, exigé du carnet

Un carnet doit pouvoir montrer qu'il sait échouer. Échelles-01 tient les deux formes : la
liste des six relais recalculés avec leur écart, et un écart **exhibé** — la comparaison que le
site fait lui-même sur sa fiche de la longueur de Planck, « environ aussi haute qu'un grand
arbre », qui donne 160 m avec les chiffres du site et 131 m avec les constantes recalculées.
Deux écarts possibles sont écartés par écrit : le nombre arrondi « $10^{27}$ m » et l'arrondi
« $7° \approx 1/50$ de cercle », tous deux énoncés par le site lui-même.

Le carnet assume sa seule fragilité : la hauteur d'un grand arbre, référence d'ordre de
grandeur et non constante sourcée. Elle est signalée dans le carnet, pas masquée.

## Exercices

Les trois exercices du carnet ne sont pas résolus et sont répartis dans le carnet, jamais
réunis à la fin : la distance comobile à d'autres paramètres et le partage de l'écart entre
$H_0$ et les densités ; l'arc d'Ératosthène, la distance de surface contre la distance à vol
d'oiseau et l'angle qu'il faudrait mesurer ; un seuil de son choix et sa propre séparation
entre taille mesurée et position symbolique.

## Sources

- *Review of Particle Physics 2020*, Particle Data Group, Prog. Theor. Exp. Phys. 2020, 083C01 —
  tableau 1.1 (p. 137), tableau 2.1 (p. 138-139), p. 461, p. 1826.
- Union astronomique internationale, **Résolution B3** (2015), p. 8 — *nominal conversion constants
  for selected solar and planetary properties*.
- *Our Mathematical Universe — 3D*, Interactive Knowledge — point de départ de l'échelle de 64
  fiches ; consulté le 12 décembre 2026 ; aucune licence d'usage déclarée, d'où l'absence de
  toute reprise de son texte ou de ses visuels.

## Installation

Python 3.10 ou plus récent, avec `numpy` et `matplotlib` pour le rendu de l'axe. Le carnet
détecte l'absence de `matplotlib` et trace alors l'axe en texte seul ; les constantes et les
calculs ne dépendent que de la bibliothèque standard.
