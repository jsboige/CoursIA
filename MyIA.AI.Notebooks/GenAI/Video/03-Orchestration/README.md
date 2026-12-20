# Orchestration vidéo · Du premier essai au fichier livré

[← Modèles avancés](../02-Advanced/README.md) · [↑ Vidéo](../README.md) · [Applications →](../04-Applications/README.md)

Sur la planche de la fleur, les pétales semblent aussi nets après interpolation qu’avant. Cherchez donc une image interpolée dans la rangée du bas. Vous n’en trouverez aucune. Les quatre instants retenus pour la comparaison tombent exactement sur les images que le générateur avait déjà produites.

Orchestrer une génération vidéo, c’est choisir un modèle, relier ses sorties à d’autres traitements et décider **où regarder pour savoir si chaque étape a fait son travail**. Vous suivrez un même plan depuis la consigne jusqu’au fichier encodé. Vous apprendrez aussi à lire les réponses du serveur quand une exécution annoncée comme réussie livre moins d’images que prévu.

Pour aborder les carnets, il faut savoir manipuler des listes et des dictionnaires en Python, lire une réponse JSON et relier cadence et durée dans les [bases de la vidéo](../01-Foundation/README.md). Les planches et les traces de calcul suffisent pour mener la première enquête.

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture).

- **Découverte** — Allez à la [planche de la fleur](#la-fleur) et retrouvez les instants communs aux deux rangées.
- **Licence** — Suivez le parcours principal pour passer de la comparaison des modèles à l’exécution d’un graphe.
- **Recherche** — Reprenez le protocole de comparaison en imposant une durée et un budget de calcul communs.

## Parcours principal — Licence

| # | Notebook | Ce qu'on y apprend | Public | Pour approfondir |
|---|---|---|---|---|
| 01 | [Comparer des générateurs](Video-03-1-Multi-Model-Video-Comparison-Python.ipynb) | Interpréter ensemble le temps de calcul, la longueur du clip et les indices de qualité. | Licence | [Comparaison](#comparaison-multi-modèles) |
| 02 | [Enchaîner génération et traitement](Video-03-2-Video-Workflow-Orchestration-Python.ipynb) | Contrôler une image source, suivre les dimensions et réutiliser un modèle chargé. | Licence avancée | [Phare](#le-phare) · [Fleur](#la-fleur) · [Lot](#le-lot) |
| 03 | [Piloter ComfyUI](Video-03-3-ComfyUI-Video-Workflows-Python.ipynb) | Soumettre un graphe, suivre le calcul et récupérer le résultat. | Licence avancée | [Graphe](#intégration-comfyui) |

## Approfondissements — Licence avancée

### Comparaison multi-modèles

En 01, les deux générateurs reçoivent la même consigne, avec une graine fixée à 42, une résolution demandée de 512 × 320 pixels et 25 étapes de diffusion. HunyuanVideo livre 17 images en 200,2 secondes. Pour Wan 2.1, le client en demande 16 et en récupère 13 en 91,1 secondes. Les deux appels figurent parmi les réussites. Avant de choisir le plus rapide, vérifiez ce que vous pourrez monter avec le résultat.

Le carnet estime la netteté par la variance de la valeur absolue du laplacien discret, sensible aux contours, et la cohérence par les écarts entre images. Imaginez un plan parfaitement immobile et très détaillé. Il pourrait satisfaire les deux critères et manquer entièrement la consigne si elle demandait une course. Le score d’efficacité du rapport JSON se lit donc avec la planche comparative et la description de la scène.

### Le phare

En 02, le premier enchaînement permet d’arrêter le travail avant l’animation. Examinez l’image que `gpt-image-1` a produite. La lanterne se détache-t-elle du ciel ? Reste-t-il assez de mer pour rendre le mouvement perceptible ?

<img src="assets/readme/vid3-workflow1.webp" width="510" alt="Un phare et sa maison se détachent sur une falaise à gauche du soleil couchant.">

Stable Video Diffusion anime cette composition. Sur la planche, prenez la lanterne et l’horizon comme repères fixes, puis suivez le bord des nuages. On peut ainsi discuter séparément du cadrage initial et des changements introduits par l’animation.

![Image source du phare suivie des images 1, 9, 17 et 25 de son animation.](assets/readme/vid3-workflow2.webp)

### La fleur

Dans le second enchaînement, LTX-Video produit directement 25 images. Après agrandissement, le programme insère un mélange à parts égales entre chaque paire consécutive. Aux 25 originaux correspondent 24 intervalles, d’où les 49 images finales.

![En haut, images 1, 9, 17 et 25 de la fleur. En bas, images 1, 17, 33 et 49 après traitement.](assets/readme/vid3-frame1.webp)

Numérotez les images à partir de 1. L’original de rang $k$ se retrouve au rang $2k-1$ après insertion. Toutes les vignettes du bas sont de rang impair. Pour juger la fluidité du mouvement, extrayez les images 16, 17 et 18 de la sortie et suivez le bord d’un pétale. Les deux images paires sont précisément celles que la planche saute.

Le même soin s’impose pour la taille. L’agrandissement demandé à Real-ESRGAN vaut deux. À partir de 512 × 320, on attendrait 1 024 × 640. La trace annonce pourtant 2 068 × 1 300, puis l’encodeur signale un ajustement à 2 080 × 1 312 pour aligner les blocs. Relevez les dimensions à chaque étape avant d’attribuer cet écart à un composant. Le chemin de secours utilise le filtre de Lanczos. À l’export, le programme demande une cadence doublée. Pour connaître la cadence inscrite dans le fichier, relisez ses métadonnées.

### Le lot

Le même carnet garde ensuite LTX-Video en mémoire et traite les consignes l’une après l’autre. Chronométrer cette boucle renseigne sur le coût d’un clip supplémentaire une fois les poids chargés. Pour estimer le délai d’une première commande, incluez le chargement.

![Quatre vues de chaque clip du lot. Les vagues et les montagnes restent reconnaissables, la flamme change fortement de forme.](assets/readme/vid3-frame2.webp)

Ce lot suggère une difficulté pour la comparaison de 01. Le changement de forme qui rend la flamme vivante inquiéterait sur une ligne de crête. Choisissez d’abord, pour chaque scène, ce qui doit bouger et ce qui devrait rester stable.

### Intégration ComfyUI

En 03, le graphe JSON relie notamment le chargement du modèle, l’encodage du texte, le module de mouvement AnimateDiff, le décodage et l’assemblage vidéo. Un premier inventaire annonce zéro nœud VideoHelperSuite. Son filtre cherche à la fois `video` et `helper` dans le nom. Le nœud `VHS_VideoCombine`, présent dans le graphe exécuté, échappe à ce test. Vérifiez les noms de classes dont le graphe a besoin avant de conclure qu’une extension manque.

La requête à `/prompt` renvoie un identifiant. Le client s’en sert pour consulter `/history/{prompt_id}` puis télécharger le résultat via `/view`. Il récupère ici seize images. Sur les huit premières, jugez séparément la continuité des reflets et la possibilité de reconnaître le lac demandé.

![Huit images successives où des bandes dorées ondulent sur un fond bleu, sans horizon visible.](assets/readme/vid3-comfyui.webp)

## Installation — tous niveaux

Depuis le dossier `GenAI`, préparez un noyau Python selon le [guide d’environnement](../../00-GenAI-Environment/README.md) avec les [dépendances communes](../../requirements.txt) et les [outils vidéo](../../requirements-video.txt). Prévoyez FFmpeg pour les exports.

- **01 et 03** — Le calcul est confié à un serveur ComfyUI. Vérifiez son adresse `COMFYUI_VIDEO_URL`, son accès `COMFYUI_VIDEO_TOKEN` et les poids présents. Le graphe de 03 utilise les extensions AnimateDiff-Evolved et VideoHelperSuite. La mémoire graphique disponible sur le serveur conditionne l’exécution.
- **02** — Le noyau charge les modèles vidéo sur sa propre machine. Vérifiez le GPU et les poids avant de lancer les calculs. La création de l’image du phare utilise un service distant et requiert `OPENAI_API_KEY`. Cet appel peut être facturé.

## Pour aller plus loin — Recherche

Constituez un jeu de consignes qui oppose une architecture immobile, une flamme et un mouvement de caméra. Fixez la durée à livrer, la cadence et la résolution de projection. Pour chaque graine, relevez les images manquantes, le temps jusqu’au premier fichier lisible et le coût des reprises. Faites ensuite classer les clips à l’aveugle selon la fidélité au mouvement demandé. Dans quelles scènes le classement des spectateurs s’écarte-t-il le plus du score de 01 ?

## Ressources — tous niveaux

- [Provenance des planches](assets/readme/MANIFEST.md) et [services GenAI](../../../../docs/genai/genai-services.md).
- [Documentation de ffprobe](https://ffmpeg.org/ffprobe.html) pour inspecter les flux après encodage.
- [Applications vidéo](../04-Applications/README.md) pour intégrer ces contrôles à la réalisation d’un projet.
