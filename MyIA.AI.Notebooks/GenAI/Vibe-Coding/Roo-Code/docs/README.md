# Documentation de la démo Roo

Ce répertoire contient la documentation complète pour la démo d'initiation à Roo.

## Contenu

- **demo-maintenance.md** : Guide de maintenance détaillé pour les développeurs et mainteneurs de la démo
- **demo-guide.md** : Guide d'introduction à la démo (à créer)
- **installation-complete.md** : Guide d'installation détaillé (à créer)

## Objectif

Cette documentation est conçue pour :

1. Faciliter la prise en main de la démo par les nouveaux utilisateurs
2. Fournir des instructions détaillées pour l'installation et la configuration
3. Guider les développeurs dans la maintenance et l'évolution de la démo

## Maintenance de la documentation

Pour maintenir cette documentation à jour :

1. Mettez à jour les guides existants lorsque des changements sont apportés à la démo
2. Ajoutez de nouveaux guides si nécessaire pour couvrir de nouvelles fonctionnalités
3. Assurez-vous que tous les liens et références sont valides
4. Indiquez la date de dernière mise à jour en bas de chaque document

## Liens vers la documentation centrale

Cette documentation est autonome mais reste intégrée au dépôt principal via des références dans :

- Le README principal du dépôt
- La documentation centrale du projet
- Les guides d'utilisation généraux

---

*Dernière mise à jour : 21 mai 2025*

## Parcours guidé : du premier échange à une consigne de projet

« Distingue dans ta réponse ce que le document affirme de ce qui reste à vérifier. » La consigne vous a aidé à relire un premier texte. Faut-il la répéter à chaque échange, l’appliquer à tout un projet ou la réserver à un mode de travail ?

Ces guides accompagnent le passage d’un essai ponctuel à une pratique que l’on peut transmettre. Commencez par une petite tâche dont vous connaissez le résultat. Vous aurez alors un point de comparaison pour juger de l’effet d’un réglage ou d’une instruction.

### Parcours principal — Découverte

| Étape | Guide | Ce qu'on y apprend | Signe de réussite |
|---|---|---|---|
| Préparer un essai | [Installation et configuration](INSTALLATION-ROO.md) | Identifier le profil de modèle et les autorisations utiles à la tâche. | Vous savez quel dossier est ouvert et quelle opération vous autorisez. |
| Dialoguer | [Première conversation](../01-decouverte/demo-1-conversation/README.md) | Fournir un contexte limité et demander une précision. | Vous retrouvez dans le document les éléments cités. |
| Changer de tâche | [Parcours guidé](ROO-GUIDED-PATH.md) | Enchaîner lecture, organisation, analyse et rédaction. | Chaque étape laisse un résultat que vous pouvez examiner. |
| Garder une consigne | [Instructions personnalisées](CUSTOM-INSTRUCTIONS-ROO.md) | Distinguer une préférence générale d’une règle de projet ou de mode. | Vous avez essayé la même tâche avec et sans la règle. |

#### Premier échange sur une fiche fictive

Créez un fichier Markdown qui contient cette phrase. « La salle de lecture ouvre le samedi matin à partir de septembre. » Demandez à Roo ce que l’on sait des horaires de la bibliothèque. Gardez la réponse, puis ouvrez une nouvelle conversation avec le même fichier et une consigne plus précise.

> Cite le passage qui justifie ta réponse. Indique à quel espace de la bibliothèque il s’applique. Termine par une question sur les renseignements qui manquent pour préparer une visite.

L’heure exacte d’ouverture est-elle donnée ? Peut-on emprunter des ouvrages le samedi ? Ces deux questions permettent d’examiner la portée de la réponse sans avoir à juger son style.

### Installation — Retrouver les démonstrations

Dans le [guide d’installation](INSTALLATION-ROO.md), repérez la configuration du modèle, les autorisations et le réglage du contexte. Vérifiez les intitulés et les identifiants disponibles dans votre version. Pour le premier échange, un répertoire d’essai avec votre fiche suffit. Laissez de côté les opérations de nettoyage qui pourraient effacer d’autres travaux.

Certains exemples de chemin commencent par `ateliers/demo-roo-code/`. Dans cette arborescence, partez du [dossier Roo Code](../README.md) et suivez directement le nom du thème. La première étape se trouve dans [01-decouverte/demo-1-conversation](../01-decouverte/demo-1-conversation/README.md). Vous pouvez aussi partir de cette page de guides et remonter d’un niveau.

### Approfondissements — Choisir la portée d’une instruction

Gardez la même consigne lorsque vous passez de la fiche de la bibliothèque à une [analyse de données](../03-assistant-pro/demo-1-analyse/README.md). Que faut-il citer quand la réponse vient d’un calcul ? Une phrase exacte peut suffire pour l’horaire. Pour une variation, il faudra savoir quelles lignes ont été retenues et quelle valeur sert de référence.

Reprenez la hiérarchie décrite dans le guide de personnalisation. Essayez une règle limitée au projet, puis changez de tâche dans une nouvelle conversation. Conservez le texte de la règle, son emplacement, la version de Roo et le mode utilisé. Si la consigne rend la [création d’une page web](../04-creation-contenu/demo-1-web/README.md) inutilement laborieuse, dans quel contexte plus étroit serait-elle utile ?

### Pour aller plus loin — Recherche

Confiez votre fiche et votre consigne à une autre personne. Comparez les réponses sur les mêmes questions et relevez les affirmations sans appui dans le texte. Refaites l’essai sur une seconde fiche où l’heure est précisée. La règle aide-t-elle à la fois à reconnaître une information absente et à restituer celle qui vient d’être ajoutée ?

### Ressources

- [Dessiner une architecture](../05-projets-avances/demo-1-architecture/README.md) puis [en documenter l’usage](../05-projets-avances/demo-2-documentation/README.md)
- [Comprendre l’origine des anciens chemins de démonstration](MIGRATION.md)
- [Maintenir une démonstration et vérifier ses liens](demo-maintenance.md)
