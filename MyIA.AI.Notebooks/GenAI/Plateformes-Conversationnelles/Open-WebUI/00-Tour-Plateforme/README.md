# Open WebUI — Du premier message au travail en groupe

[↑ Open WebUI](../README.md) · [Plateformes conversationnelles](../../README.md) · [IA générative](../../../README.md) · [Essais avec Playwright](../Playwright-OWUI/README.md)

Vous demandez un court poème sur la mer. Sous les derniers vers, votre interlocuteur vous explique que la consigne était vague et vous propose de refaire l’exercice en pleine tempête. Qui a décidé que cette conversation serait aussi un cours ?

Revenez à la zone où vous avez écrit votre message. Un tuteur y est sélectionné. Votre demande tient en une phrase, mais la réponse peut aussi dépendre de la consigne du tuteur, des documents qui lui sont accessibles et des préférences que vous lui avez confiées. Pour préparer un travail en groupe, une question s’ajoute à la première. **Quand vous partagez un échange, qu’est-ce que les autres pourront retrouver dans leur propre espace ?**

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture).

- **Pour une première visite**, suivez les images avec un navigateur. Les [repères visuels](assets/README.md) aident à reconnaître le panneau actif. Vous pouvez faire cette lecture sans compte.
- **Pour une séance de cours**, essayez le poème, préparez [un tuteur documentaire](#une-question-dont-vous-connaissez-la-source) et invitez un binôme à comparer les résultats sur des données fictives.
- **Pour préparer une instance ou un test**, suivez [les droits du groupe](#du-groupe-à-létablissement) sur les schémas, puis ouvrez le [guide de capture](capture/README.md). Il explique ce que le script peut reproduire et ce qui reste à observer.

## Parcours principal — Découverte

| Étape | Où aller | Ce qu'on y apprend | Essai à faire |
|---|---|---|---|
| 1 | [Connexion et accueil](#entrer-et-se-repérer) | Reconnaître le compte, le tuteur et le panneau actif. | Repérer le destinataire avant de saisir un texte. |
| 2 | [Conversation](#un-poème-et-une-leçon) | Distinguer une réponse du commentaire ajouté par un tuteur. | Comparer la même demande dans deux fils neufs. |
| 3 | [Espace de travail](#une-question-dont-vous-connaissez-la-source) | Relier modèle, consigne, recherche documentaire et outils. | Retrouver la phrase qui justifie une réponse. |
| 4 | [Canaux et dossiers](#qui-peut-relire-la-conversation) | Distinguer un fichier, une conversation et un message de groupe. | Faire ouvrir la ressource par un membre autorisé. |
| 5 | [Notes et réglages](#ce-qui-reste-au-prochain-échange) | Distinguer historique, préférences et souvenirs. | Changer de fil en conservant le même assistant. |
| 6 | [Administration](#du-groupe-à-létablissement) | Suivre les droits d’un compte jusqu’à une ressource. | Dessiner les limites d’accès de deux établissements. |

### Entrer et se repérer

Ouvrez l’adresse fournie pour le cours. L’instance peut demander un mot de passe, proposer une invitation ou déléguer la connexion au service d’identité de votre établissement. La présence d’un lien d’inscription laisse ouverte la question de l’approbation du compte.

![Formulaire de connexion avec champs vides et lien d’inscription](assets/01-connexion.png)

Une fois connecté, cherchez le nom de l’assistant au centre et dans la zone de saisie. À gauche, la barre de navigation donne accès à l’historique. À droite, le titre « Fichiers » indique à quoi s’appliqueront les commandes du panneau.

![Accueil avec suggestions, tuteur d’analyse de données et panneau Fichiers ouvert à droite](assets/01-premiere-vue.png)

### Un poème et une leçon

Dans le sélecteur, choisissez un assistant disponible et écrivez « Rédige un court poème sur la mer. » Sur l’image suivante, le tuteur a changé depuis l’accueil. Lisez jusqu’au dernier vers puis repérez la première phrase qui s’adresse à vous en tant qu’élève.

![Le tuteur de rédaction d’invites compose un poème, analyse la consigne et propose une réécriture](assets/02-chat-streaming.png)

Le [manifeste](assets/readme/MANIFEST.md) explique pourquoi un modèle local a servi pour cette prise de vue après l’échec du premier essai. Pour comparer deux assistants, gardez la demande identique et ouvrez un fil neuf pour chacun. Chronométrez l’arrivée du premier fragment, puis celle de la fin de la réponse. L’image fixe ne donne aucun de ces délais.

Selon le modèle, vous pourrez joindre une image ou un document, relancer une réponse ou déplier une explication affichée pendant la génération. Si un long échange est résumé pour tenir dans la fenêtre de contexte, revenez au document d’origine pour vérifier les détails importants.

## Approfondissements — Licence et recherche

### Une question dont vous connaissez la source

Dans l’espace de travail (*Workspace*), préparez deux fiches de cours fictives. L’une situe la sortie en mer un mardi, l’autre indique le matériel à emporter. Si vos droits le permettent, ajoutez-les à une base de connaissances. Si vous importez un dossier entier, vérifiez comment les sous-dossiers apparaissent après l’import.

Créez un assistant à partir d’un modèle disponible, rattachez-lui la base et donnez-lui une consigne.

> Réponds à partir des fiches de cours. Pour chaque réponse, cite le passage utilisé. Signale les renseignements qui manquent.

Demandez le jour de la sortie, puis l’heure du départ que vous avez laissée de côté. Ouvrez la source citée et cherchez les mots qui autorisent chaque réponse. Le [schéma de recherche documentaire](architecture.md) suit ce trajet de l’extraction du texte à la récupération de passages, principe de la génération augmentée par recherche, ou RAG.

Une invite enregistrée permet de rappeler la consigne par un raccourci. Un outil connecté, par exemple via MCP, peut en plus interroger un service ou agir sur une ressource. Vérifiez avec le responsable de l’instance les opérations disponibles et leur portée avant de les utiliser.

### Qui peut relire la conversation

Pour discuter de la sortie, rejoignez un canal d’exercice et envoyez-y un message fictif. Si un assistant y est associé, mentionnez-le et vérifiez avec votre binôme ce qui apparaît dans le fil commun. Pour partager un ensemble de conversations, cherchez leur dossier dans l’historique, choisissez le groupe autorisé si cette option est disponible et contrôlez l’accès depuis le compte du binôme.

![Le champ Nom du dossier est ouvert dans Fichiers, au-dessus du répertoire datasets](assets/03-dossier-equipe.png)

Le nom du fichier de cette image évoque un dossier d’équipe. Regardez pourtant le panneau de droite. Le champ « Nom du dossier » s’ouvre au-dessus de `datasets`. Le [scénario de capture](capture/tour-captures.spec.ts) cherche le premier bouton de création qui correspond au libellé. L’image s’arrête à la saisie dans « Fichiers ». Pour établir qu’une conversation a été partagée, il manque encore le choix du groupe et l’ouverture de cette conversation par son destinataire.

### Ce qui reste au prochain échange

Conservez une note sur la sortie, renommez le fil et retrouvez-le dans l’historique. Depuis le menu du compte, ouvrez les réglages. Changez la langue ou le thème. Une consigne système, elle, peut modifier la réponse aux prochaines questions.

![Réglages généraux du thème, de la langue et de la consigne système](assets/05-parametres.png)

Dans *Personnalisation*, observez séparément l’interrupteur et la liste des souvenirs. La mémoire est activée sur cette vue, encore marquée « EXPÉRIMENTAL », et la liste est vide.

![Mémoire activée dans Personnalisation avec zéro souvenir enregistré](assets/05-memoire.png)

Si l’instance le permet, enregistrez une préférence fictive pour les réponses sous forme de liste. Vérifiez sa présence, ouvrez une autre conversation et demandez quel matériel emporter. Comparez au même assistant avec un compte témoin sans souvenir. Retirez la préférence à la fin de l’essai. Le fil conservé dans l’historique et le souvenir consultable par l’assistant ont des usages différents.

### Du groupe à l’établissement

Suivez les [schémas de déploiement et de contrôle d’accès](architecture.md). Dans l’établissement A, quel groupe accorde l’accès au tuteur et à sa base ? Dans l’architecture représentée, chaque application accède à sa propre base, même lorsque le moteur de stockage est partagé. Repérez la séparation avec l’établissement B. Quelle observation permettrait de vérifier cette séparation sur une installation donnée ?

Le panneau d’administration permet, selon la version et les droits, d’examiner les comptes en attente, les rôles, les groupes, les connecteurs et les réglages d’authentification. Un compte ordinaire suffit au tour des écrans d’usage. Pour étudier l’administration sans exposer de données d’établissement, travaillez sur les schémas.

## Installation — Choisir un terrain d’essai

Le parcours initial décrivait la version 0.10.2. Les captures conservées proviennent de la version 0.11.0. Si l’interface diffère, relevez sa version, le rôle du compte et le nom du panneau. Pour refaire les images, utilisez une instance de démonstration autorisée avec des données fictives et un compte sans droits d’administration. Conservez les paramètres de connexion hors du dépôt.

Le [guide Playwright](capture/README.md) distingue les vues facultatives des prises habituelles. Inspectez les images à leur taille réelle. Les bandes magenta masquent certaines zones et les pièces jointes produites en cas d’échec peuvent échapper au masquage. Gardez ces traces privées et vérifiez aussi les données laissées sur le compte après la séance.

## Pour aller plus loin — Recherche

Choisissez un geste du tour et écrivez les observations nécessaires pour conclure à sa réussite. Pour le dossier, quel contrôle identifierait le bon panneau avant le clic ? Quel autre devrait attendre la connexion du second utilisateur ? La [série de tests Playwright](../Playwright-OWUI/README.md) prolonge l’expérience jusqu’aux essais sur plusieurs instances et à la mémoire.

## Ressources — Tous niveaux

Les [images commentées](assets/README.md) et les [schémas](architecture.md) se complètent pour préparer un cours. Pour suivre le trajet d’une requête au-delà de l’interface, poursuivez avec les [modèles locaux et leur mise en service](../../../Texte/LLMs-Locaux-Serving/README.md).
