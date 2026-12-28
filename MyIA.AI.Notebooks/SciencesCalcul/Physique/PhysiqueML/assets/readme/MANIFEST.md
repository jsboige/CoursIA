# MANIFEST des figures README

Les figures reproduisent les sorties des carnets à l’identique. La numérotation des cellules et de leurs sorties commence à zéro.

## pendule.png

- **Source** · notebook `PhysiqueML-10-Kalman-EKF-Python.ipynb` (cellule 20, output 2)
- **Alt-text (FR)** · À gauche, le filtre suit une trajectoire qui reste loin de la vérité. À droite, sous un bruit élevé, l’erreur sort de la bande prévue.
- **Description visuelle** · La courbe orange de gauche reste au-dessus de deux radians tandis que la courbe noire oscille autour de zéro. Dans le second panneau, le tracé d’erreur orange franchit les deux bords de la bande à deux écarts-types.
- **Poids** · 76.8 KB (PNG original)

## assimilation.png

- **Source** · notebook `PhysiqueML-11-EnKF-Lorenz96-Python.ipynb` (cellule 9, output 0)
- **Alt-text (FR)** · Le filtre d’ensemble suit la variable mesurée en bleu et reconstitue sa voisine non mesurée en orange.
- **Description visuelle** · Les courbes noire et bleue du panneau gauche sont presque superposées. À droite, le tracé orange suit les mêmes oscillations que la référence noire, avec un écart visible au sommet proche du pas 70.
- **Poids** · 96.6 KB (PNG original)

## localisation.png

- **Source** · notebook `PhysiqueML-11-EnKF-Lorenz96-Python.ipynb` (cellule 19, output 1)
- **Alt-text (FR)** · À gauche, erreurs des filtres avec la dynamique exacte. À droite, le forçage incorrect produit un pic d’erreur que réduit l’estimation de ce paramètre.
- **Description visuelle** · À gauche, les courbes d’erreur des filtres restent groupées après les premiers pas. À droite, le pic bleu approche 3,8 vers le pas 200. La courbe violette du filtre d’ensemble qui estime le forçage reste proche de 0,4.
- **Poids** · 163.5 KB (PNG original)
