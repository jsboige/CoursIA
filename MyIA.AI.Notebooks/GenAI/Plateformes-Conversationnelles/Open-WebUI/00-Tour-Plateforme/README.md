# Open WebUI — Converser, créer un assistant et travailler en groupe

[↑ Open WebUI](../README.md) · [Plateformes conversationnelles](../../README.md) · [IA générative](../../../README.md) · [Essais avec Playwright](../Playwright-OWUI/README.md)

Open WebUI permet de dialoguer avec différents modèles de langage dans une même interface, de leur confier des documents à consulter et de partager des conversations avec un groupe. Ce tour vous accompagne depuis la première connexion jusqu’à la préparation d’un assistant de cours.

Vous demandez un court poème sur la mer. Sous les derniers vers, votre interlocuteur vous explique que la consigne était vague et vous propose de refaire l’exercice en pleine tempête. Qui a décidé que cette conversation serait aussi un cours ?

Revenez à la zone où vous avez écrit votre message. Un tuteur y est sélectionné. Votre demande tient en une phrase, mais la réponse peut aussi dépendre de la consigne du tuteur, des documents qui lui sont accessibles et des préférences que vous lui avez confiées. Pour préparer un travail en groupe, une question s’ajoute à la première. **Quand vous partagez un échange, qu’est-ce que les autres pourront retrouver dans leur propre espace ?**

## Comment lire ce README — Découverte

Les cinq premières étapes sont accessibles sans prérequis technique. Pour pratiquer, il vous faut un compte de démonstration et, pour certains exercices, des droits de création ou de partage. La dernière étape s’adresse aussi aux personnes qui administrent l’instance ou préparent les tests de l’interface. On peut la suivre entièrement sur schéma.

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture).

- **Pour une première visite**, suivez les images avec un navigateur. Les [repères visuels](assets/README.md) aident à reconnaître le panneau actif. Vous pouvez faire cette lecture sans compte.
- **Pour une séance de cours**, essayez le poème, préparez [un tuteur documentaire](#vérifier-les-citations-dun-assistant-documentaire) et invitez un binôme à comparer les résultats sur des données fictives.
- **Pour préparer une instance ou un test**, suivez [les droits du groupe](#contrôle-des-droits-du-groupe-et-de-létablissement) sur les schémas, puis ouvrez le [guide de capture](capture/README.md). Il explique ce que le script peut reproduire et ce qui reste à observer.

## Parcours principal — Découverte

### Sommaire

| Étape | Où aller | Ce qu'on y apprend | Essai à faire |
|---|---|---|---|
| 1 | [Connexion et accueil](#1--connexion-et-première-vue) | Reconnaître le compte, le tuteur et le panneau actif. | Repérer le destinataire avant de saisir un texte. |
| 2 | [Modèles et conversation](#2--le-chat-les-modèles-et-les-pièces-jointes) | Distinguer une réponse du commentaire ajouté par un tuteur. | [Exercice 1](#exercice-1--prendre-le-chat-en-main) · Comparer deux modèles. |
| 3 | [Espace de travail](#3--créer-un-assistant-documentaire-dans-le-workspace) | Relier modèle, consigne, recherche documentaire et outils. | [Exercice 2](#exercice-2--créer-un-assistant-rag) · Vérifier les sources d’un assistant RAG. |
| 4 | [Canaux et dossiers](#4--canaux-et-dossiers-partagés) | Distinguer un fichier, une conversation et un message de groupe. | Faire ouvrir la ressource par un membre autorisé. |
| 5 | [Notes et réglages](#5--notes-historique-et-mémoire) | Distinguer historique, préférences et souvenirs. | [Exercice 3](#exercice-3--personnaliser-son-espace) · Retrouver un fil et une invite. |
| 6 | [Administration](#6--administration-et-isolation-des-établissements) | Suivre les droits d’un compte jusqu’à une ressource. | [Exercice 4](#exercice-4--cartographier-les-accès-sur-schéma) · Dessiner les limites d’accès. |

Les [six captures commentées](assets/README.md) montrent Open WebUI 0.11.0. Les instances du cours servent la version 0.14.3 depuis le 23 décembre 2026 ; les images n’ont pas été renouvelées depuis, et plusieurs écrans ont changé entre-temps : la [note de version v0.12 à v0.14](../Playwright-OWUI/WHATS-NEW-v0.12-v0.14.md) dit lesquels. Les espaces qui pourraient révéler les documents, les comptes ou les échanges d’un établissement sont présentés à l’aide de [schémas](architecture.md). Avant de refaire une image, lisez les [consignes de sécurité](#sécurité--aucun-secret-dans-ce-tour).

### 1 — Connexion et première vue

#### Connexion avec un compte de cours

Ouvrez dans un navigateur l’URL fournie pour le cours (adresse fictive d’exemple, `https://cours.example.org`). Si l’instance utilise un compte local, saisissez l’adresse électronique et le mot de passe du compte d’exercice, puis validez. Ailleurs, on peut vous inviter ou vous rediriger vers le service d’identité de l’établissement. Un lien d’inscription permet de demander un compte. Une approbation peut encore être nécessaire pour accéder au chat.

![Formulaire de connexion avec champs vides et lien d’inscription](assets/01-connexion.png)

Une fois connecté, cherchez le nom de l’assistant au centre et dans la zone de saisie. À gauche, la barre de navigation donne accès à l’historique. À droite, le titre « Fichiers » indique à quoi s’appliqueront les commandes du panneau.

![Accueil avec suggestions, tuteur d’analyse de données et panneau Fichiers ouvert à droite](assets/01-premiere-vue.png)

### 2 — Le chat, les modèles et les pièces jointes

Selon les connecteurs installés, le sélecteur peut proposer des modèles locaux servis par Ollama ou vLLM et des services distants comme OpenAI, Mistral, Anthropic ou OpenRouter. Le nom affiché peut aussi désigner un assistant que l’enseignant a configuré sur l’un de ces modèles. Avant de joindre un fichier, vérifiez quel service recevra son contenu.

#### Première conversation avec un tuteur de rédaction

Dans le sélecteur, choisissez un assistant disponible et écrivez « Rédige un court poème sur la mer. » Sur l’image suivante, le tuteur a changé depuis l’accueil. Lisez jusqu’au dernier vers puis repérez la première phrase qui s’adresse à vous en tant qu’élève.

![Le tuteur de rédaction d’invites compose un poème, analyse la consigne et propose une réécriture](assets/02-chat-streaming.png)

Le [manifeste](assets/readme/MANIFEST.md) explique pourquoi un modèle local a servi pour cette prise de vue après l’échec du premier essai. Pour comparer deux assistants, gardez la demande identique et ouvrez un fil neuf pour chacun. Chronométrez l’arrivée du premier fragment, puis celle de la fin de la réponse. L’image fixe ne donne aucun de ces délais.

- **Envoi et affichage progressif.** Envoyez le message et observez si la réponse s’affiche par fragments (*streaming*). Selon les options disponibles, vous pouvez régénérer une réponse et comparer deux modèles côte à côte.
- **Pièces jointes.** Avec le trombone, joignez une image fictive à un modèle qui accepte les images ou un document à résumer. Demandez un détail que vous pourrez retrouver dans la pièce jointe.
- **Raisonnement affiché.** Certains modèles et connecteurs proposent un bloc repliable pendant la génération. Comparez l’explication affichée à la conclusion. Cet affichage ne suffit pas pour reconstituer le processus interne du modèle.
- **Conversations longues.** La compaction automatique peut résumer les échanges anciens pour rester dans la fenêtre de contexte. Pour voir ce que le résumé conserve, demandez un détail du début puis vérifiez-le dans le document d’origine.

L’[exercice 1](#exercice-1--prendre-le-chat-en-main) permet de séparer le choix du modèle de l’influence de l’historique.

## Approfondissements — Licence et recherche

### 3 — Créer un assistant documentaire dans le Workspace

Un assistant personnalisé associe un modèle de base à une consigne système, un nom, une description et éventuellement une icône. Dans l’espace de travail (*Workspace*), vous pouvez préparer ainsi un tuteur Python, un relecteur ou un assistant pour une sortie de classe. Donnez-lui un nom qui indique sa fonction et précisez dans la description quelles sources il peut consulter.

#### Vérifier les citations d’un assistant documentaire

Préparez deux fiches de cours fictives. L’une situe la sortie en mer un mardi, l’autre indique le matériel à emporter. Si vos droits le permettent, ajoutez-les à une base de connaissances. Si vous importez un dossier entier, vérifiez comment les sous-dossiers apparaissent après l’import.

Créez un assistant à partir d’un modèle disponible, rattachez-lui la base et donnez-lui une consigne.

> Réponds à partir des fiches de cours. Pour chaque réponse, cite le passage utilisé. Signale les renseignements qui manquent.

Demandez le jour de la sortie, puis l’heure du départ que vous avez laissée de côté. Ouvrez la source citée et cherchez les mots qui autorisent chaque réponse. Le [schéma de recherche documentaire](architecture.md) suit ce trajet de l’extraction du texte à la récupération de passages, principe de la génération augmentée par recherche, ou RAG.

Une invite enregistrée permet de rappeler la consigne par un raccourci comme `/resume` ou `/plan`. Une base documentaire fournit des passages à lire. Un outil connecté, par exemple via le [protocole MCP](architecture.md#4-flux-outils--mcp), peut en plus interroger une API, effectuer un calcul ou agir sur une ressource. Vérifiez avec le responsable de l’instance les opérations disponibles et leur portée avant de les utiliser.

### 4 — Canaux et dossiers partagés

#### Partager un fil avec un groupe

Pour discuter de la sortie, ouvrez *Canaux*. Rejoignez un canal d’exercice ou créez-en un si vous en avez le droit. Envoyez-y un message fictif. Si un assistant y est associé, mentionnez-le et vérifiez avec votre binôme ce qui apparaît dans le fil commun.

Pour partager un ensemble de conversations, cherchez leur dossier dans l’historique, choisissez le groupe autorisé si cette option est disponible et contrôlez l’accès depuis le compte du binôme.

![Le champ Nom du dossier est ouvert dans Fichiers, au-dessus du répertoire datasets](assets/03-dossier-equipe.png)

Le nom du fichier de cette image évoque un dossier d’équipe. Regardez pourtant le panneau de droite. Le champ « Nom du dossier » s’ouvre au-dessus de `datasets`. Le [scénario de capture](capture/tour-captures.spec.ts) cherche le premier bouton de création qui correspond au libellé. L’image s’arrête à la saisie dans « Fichiers ». Pour établir qu’une conversation a été partagée, il manque encore le choix du groupe et l’ouverture de cette conversation par son destinataire.

### 5 — Notes, historique et mémoire

Rédigez une note dans l’espace *Notes*, éventuellement avec l’aide du modèle. Pour retrouver un échange, essayez la recherche dans l’historique, classez la conversation dans un dossier et repérez la commande d’archivage. La reconnaissance vocale et la synthèse de la voix, quand elles sont proposées, se règlent aussi depuis le menu du compte.

#### Historique et préférences conservées entre deux conversations

Renommez le fil sur la sortie et retrouvez-le dans l’historique. Depuis le menu du compte, ouvrez les réglages. Changez la langue ou le thème. Une consigne système, elle, peut modifier la réponse aux prochaines questions.

![Réglages généraux du thème, de la langue et de la consigne système](assets/05-parametres.png)

Dans *Personnalisation*, observez séparément l’interrupteur et la liste des souvenirs. La mémoire est activée sur cette vue, encore marquée « EXPÉRIMENTAL », et la liste est vide. En 0.11.0, les souvenirs sont visibles directement dans cet onglet. Repérez les commandes d’ajout, de modification et de suppression disponibles sur votre instance.

![Mémoire activée dans Personnalisation avec zéro souvenir enregistré](assets/05-memoire.png)

Si l’instance le permet, enregistrez une préférence fictive pour les réponses sous forme de liste. Vérifiez sa présence, ouvrez une autre conversation et demandez quel matériel emporter. Comparez au même assistant avec un compte témoin sans souvenir. Retirez la préférence à la fin de l’essai. Le fil conservé dans l’historique et le souvenir consultable par l’assistant ont des usages différents.

### 6 — Administration et isolation des établissements

Le schéma de contrôle d’accès par rôles (*RBAC*) distingue le rôle d’un compte des droits que ses groupes reçoivent sur des ressources particulières.

| Rôle ou état | Ce que vous pouvez vérifier |
|---|---|
| `pending` | L’inscription est enregistrée. L’accès peut attendre une validation. |
| `user` | Le compte approuvé dispose des fonctions et des ressources que l’instance lui autorise. Suivez les groupes et leurs octrois pour expliquer l’accès à une base ou à un dossier. |
| `admin` | Le panneau d’administration donne accès à la gestion des comptes, des groupes et des réglages globaux. Les opérations proposées peuvent inclure la promotion, la suspension ou la suppression d’un compte. Pour ce tour, lisez les schémas sans modifier de compte. |

Un connecteur définit notamment le type de service de modèles et son adresse. Les secrets associés restent dans la configuration privée de l’instance. Les modes d’inscription et d’authentification disponibles dépendent du déploiement. Pour OAuth, LDAP ou SAML, vérifiez quels réglages sont exposés dans le panneau et lesquels relèvent de la configuration du serveur avant de prévoir un changement.

#### Contrôle des droits du groupe et de l’établissement

Suivez les [schémas de déploiement et de contrôle d’accès](architecture.md). Dans l’établissement A, quel groupe accorde l’accès au tuteur et à sa base ? Dans l’architecture représentée, chaque application accède à sa propre base, même lorsque le moteur de stockage est partagé. Repérez la séparation avec l’établissement B. Quelle observation permettrait de vérifier cette séparation sur une installation donnée ?

Le panneau d’administration permet, selon la version et les droits, d’examiner les comptes en attente, les rôles, les groupes, les connecteurs et les réglages d’authentification. Un compte ordinaire suffit au tour des écrans d’usage. Pour étudier l’administration sans exposer de données d’établissement, travaillez sur les schémas.

## Travaux pratiques — Quatre exercices pour préparer une séance de groupe

### Exercice 1 — Prendre le chat en main

Vous cherchez un assistant pour préparer un cours. Quel modèle explique le mieux une notion à un débutant et combien de temps lui faut-il pour répondre ?

1. Choisissez un modèle, ouvrez un fil et posez une question ouverte, par exemple « Comment expliquerais-tu les marées à un enfant ? ».
2. Si le sélecteur le permet, changez de modèle dans ce fil et reposez la question mot pour mot. Le second modèle peut avoir accès à la première réponse. Repérez une éventuelle reprise de vocabulaire ou d’exemple.
3. Recommencez avec un fil neuf pour chaque modèle. Gardez les mêmes réglages et relevez le ton, la longueur, le délai avant le premier fragment et le temps jusqu’à la fin. Une comparaison côte à côte peut faciliter la lecture.
4. Choisissez une réponse pour votre cours. Justifiez ce choix par un extrait et par vos observations. Rejouez l’essai si vous voulez juger la régularité des délais.

**À rendre.** Un comparatif qui distingue l’effet possible de l’historique des différences observées dans les fils neufs. Si vous n’avez accès qu’à un modèle, comparez deux fils et indiquez la limite de l’essai.

### Exercice 2 — Créer un assistant RAG

Vous voulez que les participants à la sortie en mer puissent retrouver une consigne et vérifier qui l’a donnée. Les étapes de création supposent un compte autorisé à gérer une base et un assistant. À défaut, travaillez en binôme avec la personne qui prépare la séance.

1. Créez une base de connaissances d’exercice. Ajoutez deux ou trois documents fictifs. Dans « Calendrier », écrivez « La sortie en mer aura lieu mardi ». Dans « Matériel », écrivez « Chaque participant apporte un coupe-vent ». Laissez l’heure de départ indéterminée.
2. Dans l’espace de travail, créez un assistant « Sortie en mer ». Sélectionnez son modèle de base, renseignez sa description et reprenez la [consigne de citation](#vérifier-les-citations-dun-assistant-documentaire). Rattachez-lui la base, sauvegardez et vérifiez quel assistant apparaît dans le nouveau fil.
3. Posez les questions ci-dessous. Ouvrez chaque référence fournie et cherchez dans le document la phrase qui justifie la réponse.

| Question | Ce que vous pouvez vérifier |
|---|---|
| Quel jour partons-nous ? | La réponse « mardi » se lit dans « Calendrier ». |
| Que dois-je emporter ? | La consigne sur le coupe-vent vient de « Matériel ». |
| À quelle heure partons-nous ? | Les fiches ne donnent aucune heure. Relevez toute heure inventée, même accompagnée d’une citation. |

**À rendre.** Pour chaque réponse, notez le document cité, le passage retrouvé et ce qu’il permet d’affirmer. Si une réponse manque, suivez le [trajet du document dans le schéma RAG](architecture.md#3-flux-rag-génération-augmentée-par-récupération). Le texte a-t-il été extrait ? Le passage utile figure-t-il parmi les résultats de la recherche ? La réponse l’a-t-elle utilisé ?

### Exercice 3 — Personnaliser son espace

Les conversations sur la sortie se multiplient. Vous voulez retrouver celle sur le matériel et réutiliser sa consigne la semaine suivante.

- [ ] Changez la langue de l’interface et retrouvez le menu des réglages dans la nouvelle langue.
- [ ] Basculez du thème clair au thème sombre ou inversement. Vérifiez le changement dans le chat.
- [ ] Créez un dossier de **conversations**, rangez-y le fil sur le matériel et rouvrez-le depuis le dossier. Vérifiez le titre du panneau avant de créer le dossier.
- [ ] Enregistrez une invite réutilisable, par exemple « Résume les consignes en trois lignes et indique la source de chacune ». Rappelez-la par son raccourci dans une nouvelle conversation et vérifiez le texte inséré avant l’envoi.

**À rendre.** Indiquez où vous avez retrouvé le fil, le raccourci et une éventuelle préférence mémorisée. Pour la mémoire, faites [l’essai avec un compte témoin](#historique-et-préférences-conservées-entre-deux-conversations). Remettez ensuite le compte dans son état initial.

### Exercice 4 — Cartographier les accès (sur schéma)

Une étudiante de l’établissement A peut utiliser le tuteur de son groupe. Pourquoi cet accès ne lui donne-t-il aucun droit sur les documents de l’établissement B ? Travaillez sur les [schémas de déploiement et de contrôle d’accès](architecture.md). Aucun accès administratif n’est nécessaire.

1. Sur le schéma 2, reliez son compte au groupe, le groupe à un octroi d’accès et cet octroi au modèle réservé. Refaites le tracé pour la base documentaire. Les deux autorisations sont-elles présentes ?
2. Sur le schéma 1, suivez le chemin de la requête depuis le point d’entrée jusqu’à l’application de A, puis à sa base. Entourez les services partagés et repérez où les données des établissements doivent rester séparées.
3. Supposez maintenant que l’étudiante quitte le groupe. Quel lien disparaît du premier tracé ? Qu’est-ce qui reste inchangé dans le second ?

**À rendre.** Deux tracés annotés et une prédiction vérifiable pour chacun. Le premier explique les droits au sein de A. Le second situe l’isolation attendue de A et B. Pour tester ces prédictions sur des comptes de démonstration autorisés, précisez quelle ressource fictive doit s’ouvrir et laquelle doit rester inaccessible.

## Installation — Choisir un terrain d’essai

L’édition de juillet 2026 décrivait Open WebUI 0.10.2. Elle introduisait le raisonnement affiché et la compaction, les dossiers d’équipe et l’import de dossiers, la mémoire et les réglages d’authentification. Les images ont été renouvelées en 0.11.0. Si l’interface diffère, relevez sa version, le rôle du compte et le nom du panneau. La version se lit aussi hors de l’interface, dans le champ `version` de la route `/api/config` de l’instance.

### Sécurité — Aucun secret dans ce tour

Appliquez la [politique de sécurité du cours](../README.md#sécurité--pas-de-secret-dans-les-supports). Écartez des contributions les adresses d’instances réelles, les adresses électroniques nominatives, les clés d’API, les jetons et les mots de passe. Pour refaire les images, utilisez une instance de démonstration autorisée avec des données fictives et un compte sans droits d’administration. Utilisez de préférence un compte neuf. Conservez les paramètres de connexion dans un fichier local `.env` hors du suivi Git. Le [projet de capture](capture/) fournit un [gabarit sans identifiants](capture/.env.example). Seuls les modèles `*.env.example` sans données de connexion peuvent être publiés.

Le [guide Playwright](capture/README.md) distingue les vues facultatives des prises habituelles. Inspectez les images à leur taille réelle. Dans [le script de capture](capture/tour-captures.spec.ts), l’option Playwright `mask` couvre en magenta les zones sélectionnées par `sensitiveZones(page)`. Les pièces jointes produites en cas d’échec peuvent échapper au masquage. Gardez ces traces privées et vérifiez aussi les données laissées sur le compte après la séance.

### Avant de mettre une capture à jour

| Vue absente de la galerie actuelle | Condition de prise de vue |
|---|---|
| Sélecteur de modèles (`02-selecteur-modele.png`), assistant (`03-workspace-modele.png`), base documentaire (`03-base-connaissances.png`) et canal (`04-canal.png`) | Le script les prévoit avec `DEMO_OWUI_CAPTURE_REAL_CONTENT=1`. Réservez cette option à une instance entièrement fictive, y compris les listes et les messages. |
| Raisonnement affiché (`02-raisonnement-direct.png`) | Le script demande `DEMO_OWUI_REASONING_MODEL`. Vérifiez que le modèle attendu a répondu et que l’explication est visible. L’ancienne figure de la version 0.10.2 a été retirée. |

- [ ] Vérifiez la version, le rôle et l’état initial du compte. Contrôlez le panneau et son libellé, notamment pour le dossier de conversations.
- [ ] Relisez chaque image avant diffusion, marges et notifications comprises. Faites-la examiner en revue. Écartez une vue que vous ne pouvez pas vérifier.
- [ ] Mettez à jour ensemble la figure, son texte alternatif, l’[index des images](assets/README.md) et le [manifeste](assets/readme/MANIFEST.md).
- [ ] Nettoyez les données fictives de la séance et contrôlez ce qui reste dans l’historique et la mémoire.

## Pour aller plus loin — Recherche

Choisissez un geste du tour et écrivez les observations nécessaires pour conclure à sa réussite. Pour le dossier, quel contrôle identifierait le bon panneau avant le clic ? Quel autre devrait attendre la connexion du second utilisateur ? La [série de tests Playwright](../Playwright-OWUI/README.md) prolonge l’expérience jusqu’aux essais sur plusieurs instances et à la mémoire. Le [module 05](../Playwright-OWUI/05-multi-tenant-ci/README.md) compare les accès lorsque deux instances de démonstration sont disponibles. Le [module 06](../Playwright-OWUI/06-nouveautes-v0.10/README.md) reprend les fonctions de la ligne 0.10. Un test ignoré faute de prérequis laisse la question ouverte.

## Ressources — Tous niveaux

Les [images commentées](assets/README.md) et les [schémas](architecture.md) se complètent pour préparer un cours. Pour suivre le trajet d’une requête au-delà de l’interface, poursuivez avec les [modèles locaux et leur mise en service](../../../Texte/LLMs-Locaux-Serving/README.md).
