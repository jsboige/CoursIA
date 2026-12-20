# Vidéo · Que reste-t-il entre deux images ?

[↑ Vidéo](../README.md) · [Modèles avancés →](../02-Advanced/README.md)

À quel instant la formule $y=ax+b$ apparaît-elle dans un cours filmé ? Un modèle qui vient de regarder la vidéo la situe entre 2,5 et 3 secondes. Le programme qui a dessiné le cours donne une autre réponse. À la quatrième seconde seulement, il inscrit la formule à l’écran.

Ce petit désaccord fournit un excellent point de départ pour apprendre à travailler sur la vidéo. Vous allez fabriquer une scène dont vous connaissez chaque instant, choisir les images à montrer à un modèle et vérifier ce qu’il en dit. Puis vous changerez de rôle. Quand il faudra inventer une image manquante, quelles traces permettront encore de juger sa justesse ?

Une pratique des boucles et des tableaux en Python suffit pour commencer. Les sorties enregistrées permettent de suivre les expériences sans carte graphique ni compte de service.

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture).

- **Découverte** — Suivez le cercle blanc de 01, puis cherchez la formule dans le cours de 03.
- **Licence** — Parcourez la table dans l’ordre. Le détour par 1b permet de fabriquer votre propre montage.
- **Recherche** — Comparez les deux stratégies de sélection de 02, puis construisez une épreuve de localisation temporelle.

## Parcours principal — Licence

| # | Notebook | Ce qu'on y apprend | Public | Pour approfondir |
|---|---|---|---|---|
| 01 | [Lire, couper et assembler](Video-01-1-Video-Operations-Basics-Python.ipynb) | Passer du numéro d’une image à son instant et repérer une coupe. | Initiation | [Cadence](#cadence) · [1b](#diaporama) |
| 02 | [Interroger une vidéo par API](Video-01-2-Comprehension-Video-API-Python.ipynb) | Choisir les vues qui permettront de répondre à une question. | Licence | [Échantillonnage](#échantillonnage) |
| 03 | [Analyser un cours en local](Video-01-3-Comprehension-Video-Locale-Python.ipynb) | Vérifier séparément la lecture d’un texte et sa localisation. | Licence | [Horodatage](#horodatage) |
| 04 | [Restaurer une séquence](Video-01-4-Video-Enhancement-Python.ipynb) | Évaluer un agrandissement et reconnaître un défaut d’interpolation. | Licence avancée | [Reconstruction](#reconstruction) |
| 05 | [Animer une description](Video-01-5-Generation-Text-to-Video-Intro-Python.ipynb) | Examiner ce qui persiste d’une image générée à la suivante. | Licence avancée | [Mouvement](#mouvement) |

## Approfondissements — Licence avancée

### Cadence

Le cercle revient presque à son point de départ. Le film dure cinq secondes à 24 images par seconde. Pourquoi la dernière vignette indique-t-elle 4,96 s ? La première image commence à zéro. La dernière commence donc à $119/24$ secondes et occupe le dernier intervalle.

![Le cercle blanc passe de la droite au bas de l’écran, puis à gauche et en haut avant de revenir à droite.](assets/readme/vid1-ops.png)

Après découpage et assemblage de deux extraits, cherchez la frontière dans la différence moyenne entre images consécutives. Le pic se trouve entre les indices 47 et 48, à deux secondes. Avec huit vues réparties régulièrement, on saute de 40 à 54. En réservant deux places aux images qui encadrent le pic, on voit exactement ce qui change. Le carnet permet aussi de mesurer le coût de cette sélection en comparant lecture groupée et accès individuels sur un lecteur déjà ouvert.

### Diaporama

Le [bonus 1b](Video-01-1b-Video-Slideshow-Bonus-Python.ipynb) demande de savoir dessiner du texte sur une image avec Pillow. L’exemple assemble cinq images en cinq secondes avec `imageio`. Pour vérifier votre montage, inscrivez un numéro sur chaque carte, relisez le fichier et relevez le premier instant où chaque numéro devient visible. Vous disposez alors d’un corrigé pour la suite.

### Échantillonnage

![Du matin à la nuit, un disque, un carré, un triangle, un autre disque puis un groupe de points apparaissent sur des fonds distincts.](assets/readme/vid1-gpt5.png)

Cette planche montre le milieu de chaque scène. La requête adressée à GPT-5 utilise, elle, huit vues uniformément espacées sur dix secondes. La réponse reconnaît un cycle jour-nuit. À quoi l’attribuer ? Les couleurs, les formes et les mots incrustés donnent tous des indices. Masquez les légendes puis répétez la question. Pour étudier l’effet du choix des images, gardez les légendes et remplacez seulement les vues uniformes par les images clés proposées en 02.

### Horodatage

![Cinq écrans du cours local, de l’introduction à la conclusion. La formule est sur le troisième, le résultat chiffré sur le quatrième.](assets/readme/vid1-qwen-vl.png)

En 03, Qwen2.5-VL lit une autre vidéo. Le programme connaît le début de chaque écran et conserve ces instants pour la correction. Outre la formule annoncée trop tôt, le modèle place le résultat entre 8,5 et 9 secondes. Il est apparu à 6 secondes et la conclusion a déjà pris sa place à 8 secondes. Une réponse peut donc contenir la bonne information et conduire le spectateur au mauvais endroit. Pour comparer le service de 02 et le modèle local, il reste à leur présenter le même film avec les mêmes questions.

### Reconstruction

Le cercle rouge sert maintenant de référence. En bas, la réduction à 160 × 120 pixels a adouci les bords et les lignes du quadrillage. L’inscription dans l’image a été réduite avec le reste du dessin.

![Référence de 320 × 240 pixels en haut et entrée dégradée en bas, aux mêmes instants.](assets/readme/vid1-esrgan.png)

Real-ESRGAN agrandit ces images d’un facteur deux. En comparant chaque reconstruction à sa référence, le carnet obtient en moyenne 26,38 dB de rapport signal sur bruit de crête (PSNR) et 0,8593 de similarité structurelle (SSIM). Pour savoir ce que le réseau apporte, il faudrait mesurer aussi un redimensionnement classique sur les mêmes paires.

![Trois mélanges intermédiaires entre deux positions du disque rouge. Deux disques translucides coexistent au milieu.](assets/readme/vid1-esrgan2.png)

Dans le temps, le mélange linéaire fait pâlir le premier disque pendant que le second apparaît. Où se trouverait le centre d’un disque unique à mi-chemin ? Cet écart entre mélange des couleurs et déplacement de l’objet motive les méthodes qui estiment le mouvement.

### Mouvement

![Huit vues d’un lac de montagne animé par AnimateDiff. Les reflets et la luminosité varient autour d’une ligne de crête reconnaissable.](assets/readme/vid1-animatediff.png)

AnimateDiff ajoute un module temporel à un générateur d’images. La séquence obtenue compte seize images de 512 × 512 pixels. Suivez d’abord une crête, puis son reflet. Un changement convaincant dans l’eau serait gênant dans la montagne. Pour isoler l’effet d’un mot de la consigne, refaites la comparaison à graine aléatoire fixe. Les exemples enregistrés font varier les deux à la fois.

## Installation — tous niveaux

Dans l’[environnement GenAI](../../00-GenAI-Environment/README.md), installez les [dépendances communes](../../requirements.txt) et les [outils vidéo](../../requirements-video.txt) dans le noyau Python choisi. Vérifiez que FFmpeg est accessible. Les manipulations de 01 et 1b se font sur processeur.

Pour 02, configurez `OPENAI_API_KEY` dans le fichier local `GenAI/.env` et vérifiez le service destinataire avant d’envoyer des images. Pour 03 à 05, consultez les cellules de configuration avant de télécharger les poids. La mémoire disponible, la quantification et les versions des bibliothèques conditionnent l’exécution sur GPU. Chaque expérience construit son propre exemple.

## Pour aller plus loin — Recherche

Reprenez le diaporama. Faites apparaître une carte pendant une seconde, puis pendant une fraction de seconde. Décalez-la par rapport aux instants d’échantillonnage. Sur combien d’essais le modèle a-t-il seulement eu la possibilité de la voir ? Mesurez ensuite l’erreur d’horodatage sur les essais où elle était visible. Cette séparation entre couverture du film et précision des réponses donne un critère de choix pour l’[orchestration vidéo](../03-Orchestration/README.md).

## Ressources — tous niveaux

- [Provenance des illustrations](assets/readme/MANIFEST.md) et [parcours vidéo complet](../README.md).
- [Filtres de FFmpeg](https://ffmpeg.org/ffmpeg-filters.html) pour reproduire une coupe et contrôler la cadence.
- [Génération vidéo avancée](../02-Advanced/README.md) pour passer du paysage animé aux modèles conditionnés par une image ou un texte.
