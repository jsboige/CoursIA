# MANIFEST des figures README

Les figures reproduisent les sorties des carnets à l’identique. La numérotation des cellules et de leurs sorties commence à zéro.

## calibration.png

- **Source** : notebook `RLPT-00-Reward-Model-Bradley-Terry-Python.ipynb` (cellule 26, output 1)
- **Alt-text (FR)** : Aux deux extrémités du graphique, les fréquences observées sont plus proches de 0,5 que les probabilités prédites.
- **Description visuelle** : Chaque point compare une probabilité moyenne de préférence, en abscisse, à la fréquence du choix, en ordonnée. À droite, pour une prédiction moyenne de 0,940, la fréquence vaut 0,776.
- **Poids** : 32.4 KB (PNG original)

## longueur.png

- **Source** : notebook `RLPT-00c-Anatomie-Reward-Hacking-Python.ipynb` (cellule 21, output 0)
- **Alt-text (FR)** : Le score appris et la longueur montent tandis que la proportion de réponses correctes chute presque à zéro.
- **Description visuelle** : Les trois panneaux ont en abscisse les étapes de PPO. La courbe bleue du score et la courbe orange de la longueur augmentent puis plafonnent, tandis que la courbe rouge de la qualité décroît.
- **Poids** : 53.3 KB (PNG original)

## divergence.png

- **Source** : notebook `RLPT-01-PPO-RLHF-Petit-Modele-Python.ipynb` (cellule 20, output 0)
- **Alt-text (FR)** : La récompense moyenne atteint un plateau tandis que la divergence avec la politique de référence diminue après un pic.
- **Description visuelle** : En abscisse figurent les itérations de PPO. La courbe bleue se stabilise à 1. La courbe rouge de divergence par jeton culmine autour de 0,65 puis décroît vers 0,46. Les plages colorées montrent la dispersion entre graines.
- **Poids** : 60.7 KB (PNG original)
