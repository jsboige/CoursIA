# Open WebUI — Lire les écrans du tour de la plateforme

[← Tour de la plateforme](../README.md) · [Refaire les captures](../capture/README.md) · [Provenance des images](readme/MANIFEST.md)

Une collègue vous envoie une capture intitulée « dossier d’équipe ». Elle voudrait savoir si ses étudiants ont désormais accès à la conversation. Vous agrandissez l’image. Au-dessus du champ « Nom du dossier », vous lisez « Fichiers ». Que pouvez-vous lui répondre ?

Dans Open WebUI, plusieurs espaces se côtoient autour d’une même conversation. Pour vous orienter, commencez par repérer **sur quoi porte l’action**. Le texte en bas de l’écran s’adresse à l’assistant. Le panneau latéral organise des fichiers. Les réglages de mémoire concernent le compte. Changer de panneau suffit à changer la portée d’un geste.

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture).

- **Pour une première visite**, ouvrez les images du [parcours](#parcours-principal--découverte) dans l’ordre. Le [tour guidé](../README.md) replace chaque écran dans son usage.
- **Pour préparer une séance**, proposez [le cas du dossier](#approfondissements--qui-peut-ouvrir-le-dossier) avant de dévoiler le nom du fichier.
- **Pour documenter une autre version**, comparez les [conditions de prise de vue](#installation--consulter-ou-renouveler-les-images) et l’expérience sur [la mémoire](#pour-aller-plus-loin--recherche).

## Parcours principal — Découverte

| Étape du tour | Écran à ouvrir | Ce qu'on y apprend |
|---|---|---|
| 1 · Entrer | [Connexion](01-connexion.png) | Le formulaire a fini de s’afficher. Les deux champs sont vides. Le lien d’inscription laisse encore ouverte la question de l’approbation du compte. |
| 1 · Se repérer | [Première vue](01-premiere-vue.png) | Un assistant est déjà sélectionné. Distinguez les suggestions de départ, la zone où écrire et le panneau « Fichiers » à droite. |
| 2 · Dialoguer | [Réponse du tuteur](02-chat-streaming.png) | À la demande d’un poème, le tuteur ajoute un commentaire et un exercice de reformulation. Où finit le poème et où commence la leçon ? |
| 5 · Régler le chat | [Général](05-parametres.png) | Le thème et la langue côtoient une consigne système. Les premiers agissent sur votre interface. La consigne peut infléchir une réponse. |
| 5 · Retrouver une préférence | [Personnalisation](05-memoire.png) | La mémoire est activée et le compteur indique zéro souvenir. Les deux indications sont compatibles. |

Relisez le poème. Pourriez-vous deviner quel modèle l’a composé ou combien de temps il a fallu pour en afficher le premier vers ? Le [manifeste](readme/MANIFEST.md) précise que la configuration initiale avait échoué et que le tuteur a été relié à un modèle local pour cette prise de vue. Quant à la vitesse de défilement, il faudrait observer la réponse en train de s’écrire.

## Approfondissements — Qui peut ouvrir le dossier

La [sixième image](03-dossier-equipe.png) explique pourquoi le tour laisse le dossier d’équipe sans illustration. Le [script](../capture/tour-captures.spec.ts) choisit le premier bouton de création de dossier qu’il trouve. Dans cette vue, le panneau « Fichiers » répond. On voit un champ de saisie, sans confirmation de création ni indication de destinataire.

Pour répondre à votre collègue, retrouvez avec elle la **conversation** à partager, le dossier qui la contient et le groupe autorisé. Sur une instance de démonstration, vérifiez ensuite ce qu’un membre du groupe peut ouvrir depuis son propre compte. Chacune de ces observations lève une incertitude différente.

Les [schémas de contrôle d’accès](../architecture.md) prolongent cet exercice en reliant les rôles aux ressources accessibles. Pour explorer les bases de connaissances, suivez aussi le trajet d’une requête dans le schéma de recherche documentaire. Le dossier ne contient encore aucune image de ces bases, du sélecteur de modèles, du raisonnement affiché en direct, de l’édition d’un modèle personnalisé ou des canaux.

## Installation — Consulter ou renouveler les images

Un navigateur suffit pour lire ces PNG de 1 440 × 900 pixels. Le manifeste les rattache à Open WebUI v0.11.0. Si les commandes ont changé de place, comparez d’abord le titre du panneau et l’objet sélectionné.

Après une mise à niveau, suivez le [guide de capture](../capture/README.md). Les bandes magenta recouvrent des zones ciblées. Des libellés de modèles, d’assistants ou de fichiers restent lisibles. Avant toute diffusion, examinez chaque image à sa taille réelle, y compris les marges et les notifications. Écartez toute vue contenant une adresse d’instance réelle, une identité, un secret ou un document privé. Faites relire la nouvelle sélection en revue de contribution.

## Pour aller plus loin — Recherche

Essayez de séparer l’effet de la mémoire de celui du fil de discussion. Sur un compte de démonstration, enregistrez une préférence fictive et vérifiez sa présence dans les réglages. Ouvrez ensuite une conversation neuve et posez une question pour laquelle cette préférence changerait la réponse. Répétez l’essai sur un compte témoin sans souvenir avec le même assistant et la même question. Quels résultats faudrait-il reproduire avant d’attribuer la différence à la mémoire ?

## Ressources — Tous niveaux

- Le [tour de la plateforme](../README.md) accompagne les premières manipulations.
- Le [manifeste des figures](readme/MANIFEST.md) décrit les conditions de chaque prise de vue.
- Le [projet Playwright](../capture/README.md) précise les scénarios facultatifs et les précautions à prendre pour les rejouer.
