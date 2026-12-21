# Retouche d’image avec Roo — Où est la seconde image ?

[↑ Création de contenu](../README.md) · [← Composer et choisir ses couleurs](../design/README.md)

Sur le portrait, les cheveux blancs se détachent devant une arcade sombre. Plus bas, le revers de la veste se confond presque avec la pierre. Si l’on vous demandait de mieux séparer le personnage du décor, par quelle zone commenceriez-vous ?

Le [texte qui accompagne le portrait](description-image.txt) décrit un résultat en détail, jusque dans la texture du tissu et la lumière sur le visage. Vous trouverez bien [l’original](Alberic.png) dans le dossier. Le fichier retouché annoncé dans le texte en est absent. C’est une bonne occasion de travailler sur ce qui sépare une consigne précise, une opération réalisée et un effet que l’on peut constater.

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture).

- **Pour apprendre à regarder**, confrontez la description au portrait et choisissez un détail à préserver.
- **Pour préparer une retouche**, écrivez une consigne locale et une méthode de comparaison sur copie.
- **Pour examiner le programme**, suivez le trajet de l’image dans le script Python, du fichier d’entrée à la réponse attendue du service.

## Parcours principal — Découverte

| Étape | Support | Ce qu'on y apprend | À produire |
|---|---|---|---|
| Décrire | [Portrait en PNG](Alberic.png) et [description](description-image.txt) | Séparer une observation de la préférence de la personne qui commande la retouche. | Une annotation localisée. |
| Choisir un geste | [Instructions de traitement](instructions-traitement.md) | Distinguer une correction de couleur, une sélection du fond et une préparation pour le Web. | Un réglage et le détail à surveiller. |
| Examiner une automatisation | [Notice](documentation_generation_images.md) et [script](retouche_image.py) | Retrouver la configuration lue par le programme et la forme de réponse qu’il sait exploiter. | Les conditions d’un essai reproductible. |

### Commencer par une observation

Ouvrez le portrait entier, puis regardez les cheveux, le col de chemise et le bord de l’épaule à leur taille réelle. Le fichier carré mesure 1 152 pixels de côté. À quel endroit un flou appliqué au fond risquerait-il le plus de toucher la silhouette ?

Dans la description, relevez une phrase que vous pouvez vérifier sur l’original et une autre qui demanderait de disposer du second fichier. « La main repose sur un muret » et « les détails du costume sont plus nets » ne se vérifient pas de la même façon. Pour la seconde, il faut pouvoir montrer les deux versions à la même échelle.

### Écrire une consigne qui permette de revenir en arrière

Donnez à Roo une tâche assez étroite pour pouvoir juger le résultat. Vous pouvez travailler à partir de votre propre description, sans transmettre le portrait.

> Je veux atténuer la présence des pierres derrière l’épaule tout en conservant les cheveux fins et le bord du revers. Propose une méthode par masque dans mon éditeur. Indique à quel grossissement contrôler le contour, comment désactiver la modification et quel défaut ferait reprendre la sélection.

Comparez la réponse à la procédure de remplacement du fond dans les [instructions](instructions-traitement.md). La sélection et l’examen des bords restent utiles même si vous conservez le décor. Une dominante de couleur sur tout le portrait demanderait une autre intervention. Retrouvez la procédure de balance des couleurs et expliquez pourquoi elle changerait aussi la chemise.

## Installation — Travailler sur une copie

Pour l’exercice visuel, une visionneuse et un éditeur qui gère les calques et les masques suffisent. Conservez l’original, la version de travail modifiable et l’export sous des noms distincts. Notez le logiciel et sa version, car les menus des procédures illustrées peuvent avoir changé.

La lecture du script peut se faire hors ligne. Pour en consulter l’aide avec Python 3, préparez un environnement virtuel disposant de `requests` et `python-dotenv`, puis lancez depuis ce répertoire la commande suivante.

```bash
python retouche_image.py --help
```

L’aide décrit les options `--image` et `--output`. Le programme résout les chemins relatifs à partir du répertoire du script. Une exécution de retouche peut transmettre le contenu de l’image à un service distant et consommer un quota. Pour tout essai de ce type, choisissez une image dont vous pouvez autoriser le traitement, vérifiez la destination et réservez un nom de sortie libre. Gardez les clés hors des échanges et du dépôt.

## Approfondissements — Du fichier à la réponse du service

Suivez [le programme](retouche_image.py) en cherchant les points où le format change.

1. `encode_image` lit le fichier et en code les octets en base64. La requête les présente comme un PNG. Cette opération prépare les données au transport, sans modifier le contenu visuel.
2. `retouche_image` lit l’adresse du service et le modèle dans `LLM_BASE_URL` et `LLM_VISION_MODEL`, avec des valeurs par défaut. Le chargement de `.env` vise ici le dossier `Roo-Code`. Vérifiez la configuration réellement utilisée avant de reprendre les indications de la notice.
3. Le programme examine le texte de la réponse à la recherche d’un lien, puis tente de télécharger son contenu et de l’écrire dans le fichier de sortie. Un service capable de commenter une image peut fort bien répondre par une description seule. Dans ce cas, où le programme s’arrête-t-il ?

Relisez la dernière phrase des instructions envoyées au modèle. Elle demande une image seule. Le code de lecture, lui, attend de trouver une adresse dans du texte. Avant d’attribuer un échec au choix des mots décrivant le portrait, confrontez ce que le service renvoie au format attendu par le script. Même si un fichier est écrit, ouvrez-le et vérifiez son contenu avant de conclure.

## Pour aller plus loin — Recherche

Préparez pour le Web deux exports d’une même copie en faisant varier un seul paramètre de compression. Notez les dimensions, le poids et le format. À taille de lecture identique, quel détail du tissu ou des cheveux permet encore de distinguer les fichiers ? Reprenez l’essai sur une vignette. Le choix dépendra-t-il davantage de la retouche ou de l’usage final ?

Pour un travail de restauration, gardez aussi la liste des interventions. Un détail reconstruit peut sembler naturel sans avoir jamais été visible dans l’original.

## Ressources — Tous niveaux

- [Exemples de correction, de restauration et d’export](instructions-traitement.md)
- [Contraste et composition](../design/README.md)
- [Préparer une publication et son visuel](../demo-2-reseaux-sociaux/README.md)
