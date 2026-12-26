# Architecture d’AI Engine — De la page WordPress au modèle

[← AI Engine](../README.md) · [Plateformes conversationnelles](../../README.md) · [Visite de l’interface](../00-Tour-Plateforme/README.md) · [Instance jetable](../instance-jetable/README.md)

Sur le site de Maison Valmont, le lecteur peut demander quels livres publie la maison d’édition. Il voit une fenêtre de conversation et obtient une réponse en français. Qu’est-ce qui, dans ce trajet, oblige le modèle à consulter le catalogue avant de répondre ?

Pour le découvrir, suivez la question. WordPress affiche une page qui désigne un chatbot. AI Engine retrouve les consignes du profil et les informations à joindre au message. Un environnement indique où envoyer la demande et quel modèle solliciter. Le moteur produit du texte que le site restitue au lecteur. Il manque encore une étape pour pouvoir citer un livre du catalogue de manière fiable. Il faut retrouver la fiche du livre et la transmettre au modèle.

Cette carte s’adresse à qui choisit les fonctions à activer sur un site WordPress ou prépare les premiers essais par l’API. Vous pouvez la lire sans programmer. Les exemples proviennent d’une installation de démonstration utilisant l’édition gratuite d’AI Engine 3.7.0. Les droits et les réglages disponibles dépendent de l’édition et de la version.

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture).

- **Vous découvrez l’extension.** Suivez le [parcours principal](#parcours-principal--découverte) et ouvrez la [note sur les modules](architecture-en-modules.md).
- **Vous configurez le site.** Cherchez dans les [approfondissements](#approfondissements--licence) quelle expérience permet de vérifier votre réglage.
- **Vous évaluez un système.** Examinez [le choix des outils](#un-agent-devant-deux-catalogues) et les [conditions de comparaison](#pour-aller-plus-loin--recherche).

## Parcours principal — Découverte

La [note d’architecture](architecture-en-modules.md) regroupe les fonctions selon le rôle qu’elles jouent. L’onglet *Modules* de la [visite](../00-Tour-Plateforme/README.md) les rassemble aussi par usage. Une même demande traverse plusieurs de ces groupes.

| Point de vue | Où regarder | Ce qu'on y apprend |
|---|---|---|
| Visiteur (*Client*) | Chatbot, formulaire, recherche | Quel contenu est intégré dans la page et quelles informations le visiteur peut fournir. |
| Serveur (*Server*) | Connaissances, orchestration, modération | Quelles sources ou actions peuvent enrichir la requête et quels traitements sont disponibles. |
| Équipe éditoriale (*Admin*) | Assistant de rédaction, générateurs, Playground | Où préparer un contenu, essayer un modèle ou modifier les réglages avant publication. |

Un exemple minimal suffit pour séparer ces rôles. Dans le [script qui prépare Valmont](../instance-jetable/seed-valmont.php), cherchez la salutation, puis les champs `contentAware` et `embeddingsEnvId`. La première est écrite en toutes lettres. Le contexte de page est désactivé et aucun environnement d’indexation n’est choisi pour le profil. Le chatbot peut accueillir un lecteur même si aucune fiche de livre ne lui parvient.

## Approfondissements — Licence

### Ce que WordPress conserve

Un **chatbot** est décrit par un document de configuration. Le carnet [Configurer les chatbots](../03-Functional/03-1-Chatbots/AIEngine-02-Configurer-chatbots-par-l-API-Python.ipynb) part du profil d’accueil pour en créer ou mettre à jour un autre, chargé de répondre comme un comité de lecture. Dans cette API, l’écriture porte sur la liste des profils. Il faut donc lire la liste, apporter la modification, puis vérifier par relecture que les autres profils sont toujours présents. Les consignes relues permettent de vérifier l’enregistrement. Poser ensuite la même question aux deux assistants permet d’étudier leur effet sur les réponses.

Un **formulaire** suit le cycle de publication d’un contenu WordPress. Dans [Administrer les formulaires](../03-Functional/03-2-Forms/AIEngine-03-Administrer-les-formulaires-Python.ipynb), la première création renvoie un identifiant et conserve le titre. Le contenu reste vide et le statut vaut `draft`. La suite montre comment écrire puis retrouver un contenu publié. Avant de conclure que le formulaire est prêt, vérifiez successivement le titre, le contenu enregistré, le statut et le rendu visible par le visiteur.

### Ce qui arrive au modèle

Une pièce jointe peut être enregistrée sans que son contenu intervienne dans la réponse. Le carnet sur la [mémoire éphémère](../03-Functional/03-1-Chatbots/AIEngine-10-Memoire-ephemere-du-chatbot-Python.ipynb) compare les horodatages de création et d’expiration d’une fiche. Une heure les sépare dans cet essai. Comment savoir si le modèle a effectivement reçu le fichier pendant cet intervalle ?

Dans [Joindre un fichier au chatbot](../03-Functional/03-1-Chatbots/AIEngine-11-Joindre-un-fichier-au-chatbot-Python.ipynb), un fichier texte reçoit des métadonnées alors que le marqueur inséré dans son contenu reste absent de la réponse. Le carnet poursuit avec une image dont les deux zones sont rouge et bleue. Avec le fichier, le modèle cite les deux couleurs. Sans fichier, il propose encore des tons de bleu. **Le rouge est ici l’indice qui distingue les deux essais.** En répétant l’expérience avec des couleurs choisies au hasard, vous pourriez estimer combien de réponses s’expliquent par une simple supposition.

Pour répondre à partir de tout un catalogue, la difficulté passe de la transmission d’un document à la sélection des bons extraits. Dans [RAG et embeddings](../03-Functional/03-3-RAG-et-Embeddings/README.md), l’extension expose des réglages d’environnement. Sur l’édition étudiée, les opérations d’indexation et de recherche nécessaires à la suite du cours restent indisponibles par l’API gratuite. Une simulation NumPy permet d’étudier le classement des passages. Elle laisse à vérifier sur un système effectivement déployé quels documents sont accessibles à chaque lecteur.

### Le choix du moteur

Un environnement de type `custom` relie l’extension à un serveur compatible avec le format d’API attendu. Même si vous hébergez le modèle sur votre propre machine, il s’exécute dans un service séparé. Le bon choix pour une conversation peut être inutilisable pour calculer des vecteurs ou interpréter une image. Pour chaque usage, identifiez le service, le modèle demandé et la réponse effectivement obtenue.

Le carnet [Brancher plusieurs fournisseurs](../03-Functional/03-5-Multi-Provider/AIEngine-05-Brancher-des-providers-Python.ipynb) illustre un piège de configuration. Après une mise à jour partielle, le nombre de clés de réglages reste identique alors que l’environnement local initial a disparu de la liste. Une comparaison des identifiants avant et après l’écriture aurait révélé ce changement immédiatement.

### Un agent devant deux catalogues

Le protocole MCP (*Model Context Protocol*) permet à un client de découvrir et d’appeler des outils. Le sens de la relation détermine où chercher le réglage.

- **WordPress fournit des outils.** Le serveur MCP du site propose à un client externe des opérations sur ses contenus, avec les autorisations du site.
- **Un assistant utilise des outils externes.** La fonction *Orchestration* prévoit la connexion à d’autres serveurs. Ce réglage est distinct de l’exposition du site.

Dans [Consommer et exposer le MCP](../03-Functional/03-4-MCP-Server/AIEngine-08b-Consommer-vs-exposer-le-MCP-Python.ipynb), c’est **le client du carnet** qui réunit les outils du site et ceux d’un serveur de fichiers. Le catalogue combiné ne comporte aucun nom en double. Pourtant, sur 400 réponses du premier modèle, 101 désignent un outil de l’autre serveur que celui attendu. Deux outils aux noms différents peuvent sembler également plausibles pour une consigne telle que « ouvre ce document ».

Pour juger ce résultat, distinguez le choix d’un outil et son exécution. Une erreur de sélection dans une série de réponses ne signifie pas qu’autant de modifications ont été apportées au site. Pour étudier les effets d’une écriture, le carnet suit séparément la création, la relecture et la suppression d’un brouillon de démonstration.

## Installation — Tous niveaux

La note et les [captures](../00-Tour-Plateforme/README.md) se lisent directement. Pour manipuler l’API, préparez [Maison Valmont](../instance-jetable/README.md), puis ouvrez [Présenter AI Engine par son API](../03-Functional/03-5-Multi-Provider/AIEngine-01-Presenter-AI-Engine-Python.ipynb). Vérifiez d’abord l’identité du site et les profils retournés. Les expériences d’écriture s’effectuent sur cette instance jetable avec des données fictives.

## Pour aller plus loin — Recherche

**Une fonction de plus aide-t-elle le lecteur ?** Préparez une liste de questions dont certaines portent sur des livres absents du catalogue. Comparez les réponses avec et sans extraits documentaires. Relevez les titres effectivement retrouvés, les références inventées et les demandes pour lesquelles l’assistant reconnaît justement manquer d’information.

**Où intégrer l’assistant ?** Le [cas d’usage éditorial](../04-Cas-Usage-livresagites/livresagites-parcours.md) suit les fonctions implantées dans un site. Le [comparatif avec Open WebUI](../02-Comparatif/comparatif-owui-vs-ai-engine.md) aide à décider ce qui gagnerait à rester dans WordPress et ce qui pourrait relever d’un espace de travail autonome. Examinez séparément les [fonctions de base](../02-Comparatif/comparatif-owui-vs-ai-engine.md#fonctionnalités-cœur), la [recherche documentaire](../02-Comparatif/comparatif-owui-vs-ai-engine.md#rag-et-embeddings), les [outils MCP](../02-Comparatif/comparatif-owui-vs-ai-engine.md#mcp-model-context-protocol) et le [coût](../02-Comparatif/comparatif-owui-vs-ai-engine.md#coût).

## Ressources — Tous niveaux

- [Carte des modules](architecture-en-modules.md) · [Fiche publique de l’extension](https://wordpress.org/plugins/ai-engine/).
- [Parcours par l’API](../03-Functional/README.md) · [Chatbots](../03-Functional/03-1-Chatbots/README.md) · [Formulaires](../03-Functional/03-2-Forms/README.md) · [Recherche documentaire](../03-Functional/03-3-RAG-et-Embeddings/README.md) · [MCP](../03-Functional/03-4-MCP-Server/README.md) · [Choix du moteur](../03-Functional/03-5-Multi-Provider/README.md).
