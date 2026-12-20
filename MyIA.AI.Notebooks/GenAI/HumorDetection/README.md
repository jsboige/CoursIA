# Détecter l'humour — sur quoi deux lecteurs peuvent-ils s'accorder ?

[↑ IA générative](../README.md) · [Corpus de sophismes](../FallacyDetection/README.md) · [Mesures d'accord](../../IIT/ICT-Series/ict/humor_agreement.py)

« Quel est le comble pour un électricien ? De ne pas être au courant. » Retirez le point d'interrogation. Le double sens demeure. Pourtant, le détecteur du [carnet d'introduction](Humor-01-humor-intro-Python.ipynb) vient de changer d'avis.

La règle cherche un point d'interrogation ou d'exclamation. Sur les dix exemples du cours, elle classe correctement six textes. Une règle qui répond systématiquement « humour » en classerait sept correctement. Avant même d'entraîner un modèle, il faut donc choisir ce que l'on veut reconnaître. Deux lecteurs peuvent percevoir une plaisanterie, hésiter sur ce qui la fait fonctionner et la trouver drôle à des degrés très différents.

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture). Commencez par annoter les exemples français en cachant leurs étiquettes. Si vous connaissez déjà la différence entre détection et classification, passez aux [résultats des pilotes](#deux-pilotes-sur-le-même-corpus). Ils portent sur un autre matériau, des textes courts en anglais.

## Parcours principal — Licence

| # | Notebook | Ce qu'on y apprend | Public | Pour approfondir |
|---|---|---|---|---|
| 01 | [Du repérage de l'humour à sa typologie](Humor-01-humor-intro-Python.ipynb) | Étiqueter les textes, compter les mécanismes comiques et chercher les erreurs d'une règle de ponctuation. | Python élémentaire | [Construire un désaccord utile](#un-texte-trois-questions) |

### Un texte, trois questions

1. **Détecter.** Le texte cherche-t-il à faire rire ? Le carnet oppose sept exemples humoristiques à trois témoins.
2. **Décrire.** Le ressort dominant tient-il aux mots, à une convention sociale ou à une référence culturelle indispensable pour comprendre la chute ? Le carnet répartit les sept exemples en deux jeux de mots, trois cas sociaux et deux références de contexte.
3. **Évaluer.** Quelle intensité attribuez-vous à l'effet comique ? Le [protocole d'annotation](../../../scripts/humor_detection/annotation_campaign.py) sépare cette question de la forme et propose une échelle de zéro à trois.

La correction fournie dans le carnet retrouve toutes les étiquettes de référence. Pour étudier l'accord entre deux personnes, demandez à chacune d'annoter les exemples avant d'ouvrir la correction. Relevez d'abord les cas où toutes deux ont vu de l'humour. Sur combien d'entre eux ont-elles choisi des formes différentes ?

## Approfondissements — Licence avancée

### Deux pilotes sur le même corpus

Dans les rapports, deux modèles de familles différentes annotent des extraits de ColBERT Humor. Le jeu source distingue les textes humoristiques des témoins. Il ne donne aucune référence humaine pour la forme dominante ou l'intensité. Les résultats ci-dessous mesurent donc à quel point les deux modèles s'accordent.

Le coefficient kappa corrige la proportion d'accords observés en tenant compte des fréquences avec lesquelles chacun utilise les catégories. Une valeur de un correspond à l'accord parfait. Une valeur proche de zéro est compatible avec l'accord attendu quand chacun choisit indépendamment selon ses propres fréquences.

| Rapport | Forme, kappa et paires | Intensité, kappa et paires | Second classement de la forme, kappa et paires |
|---|---|---|---|
| [Essai sur 10 textes](../../../scripts/results/humor-20301-pilot-10.json) | 0,667 sur 10 | 0,769 sur 9 | 1,000 sur 8 |
| [Essai sur 500 textes](../../../scripts/results/humor-20301-pilot-500.json) | 0,337 sur 456 | 0,524 sur 495 | 0,429 sur 443 |

Les deux rapports portent la même empreinte du corpus. Les dix identifiants du petit pilote figurent aussi dans le grand échantillon. Pour chaque question, seules les réponses interprétables des deux côtés forment une paire. À la première attribution de forme, les deux modèles choisissent la même catégorie dans 269 cas sur 456. L'accord brut atteint ainsi 59 %. Les fréquences de réponse suffiraient déjà à produire environ 38 % d'accords par hasard. Le kappa vaut alors environ 0,34.

### Reclasser le même texte

On redemande ensuite la forme en reformulant la question et en présentant les choix après le texte dans un ordre tiré au sort. Cela modifie plusieurs aspects de la consigne à la fois. Deux mesures deviennent possibles. Pour la **stabilité individuelle**, Qwen retrouve son propre choix initial 422 fois sur 500 et GLM 272 fois sur 443. Pour l'**accord entre modèles**, on compare leurs secondes réponses aux mêmes textes. C'est cette dernière mesure qui figure à droite du tableau.

Dans le grand pilote, le kappa du second classement passe sous le seuil de 0,6. Le script demande alors une justification supplémentaire dans les cas où un modèle a changé d'avis. Le rapport recense 249 demandes de désambiguïsation. Les réponses initiales restent disponibles. Le seuil signale les cas à examiner, sans éliminer les textes.

**Exercice.** La question de forme impose de choisir l'un des trois mécanismes, y compris pour un témoin jugé sans humour. Ajoutez une possibilité « sans objet », puis distinguez les changements d'accord dus au repérage de l'humour de ceux qui portent sur son mécanisme.

## Installation et données

Le carnet fonctionne en Python avec des exemples construits pour le cours. La lecture des rapports ne nécessite ni téléchargement du corpus ni clé. Pour vérifier le tirage, utilisez une copie locale du CSV avec les colonnes `text` et `humor`. Depuis la racine du dépôt, adaptez les chemins de cette commande.

```bash
python scripts/humor_detection/annotation_campaign.py --dry-run --corpus chemin/dataset.csv --out essais-humour --limit 500 --seed 42
```

Ce mode vérifie la répartition des textes avant les appels. Une campagne complète utilise deux clients de modèles et conserve les réponses pour reprendre le calcul. Les [tests du protocole](../../../scripts/humor_detection/tests/test_annotation_campaign.py) montrent comment examiner cette reprise hors ligne.

Pour réutiliser les données, relevez le canal d'obtention. Le grand rapport distingue la mention MIT du dépôt de téléchargement et la licence CC BY 4.0 de la [fiche de données](https://doi.org/10.21227/fw8e-z983). Le petit rapport ne cite que cette dernière malgré la même adresse de téléchargement. Conservez l'attribution, la provenance, l'empreinte et la référence de la [publication](https://arxiv.org/abs/2004.12765). Le corpus complet reste hors du dépôt.

## Pour aller plus loin — Recherche

Les [paires de textes contrôlées](../../IIT/ICT-Series/ict/humor_pairs.py) offrent un moyen de revenir au jeu de mots de l'ouverture. Gardez cette fois la ponctuation et remplacez la chute par une phrase qui n'a qu'un sens. Quelle mesure devrait changer en premier ? La [détection de sophismes](../FallacyDetection/README.md) reprend le même principe en gardant le scénario et le locuteur pour faire varier le raisonnement.
