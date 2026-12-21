# AI Engine pour WordPress — Du bureau de l’éditeur à la page du lecteur

[↑ Plateformes conversationnelles](../README.md) · [IA générative](../../README.md) · [Open WebUI](../Open-WebUI/README.md)

Sur le site de Maison Valmont, un lecteur demande quels genres publie la maison. L’assistant lui parle de romans, d’essais et de poésie. Dans le premier carnet de la série, un modèle à qui l’on demande de présenter Maison Valmont se demande s’il s’agit d’un hôtel particulier. Des deux réponses, laquelle vous donnerait envie d’ouvrir les réglages ?

Il y a une bonne raison de commencer par la plus convaincante. Dans le profil préparé pour la visite, le nom de la maison figure dans la salutation. On y trouve aussi des consignes sur la manière de répondre. **Où sont les livres ?**

AI Engine ajoute à WordPress des assistants qui peuvent accueillir un visiteur, aider à rédiger une page ou donner accès aux contenus du site. L’intérêt de cette intégration tient à la proximité des textes, des personnes qui les préparent et des lecteurs. Pour faire bon usage de cette proximité, il faut savoir à quel moment un texte passe de la bibliothèque du site à la conversation, puis de la conversation à une page publique.

Maison Valmont est une maison d’édition fictive. Ses écrans, ses carnets et les essais au navigateur permettent de suivre ces passages sans mettre en jeu de vrais manuscrits. Une [étude de terrain](04-Cas-Usage-livresagites/livresagites-parcours.md) donne ensuite à voir les choix d’une équipe éditoriale en activité.

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture).

- **Pour découvrir**, ouvrez le [tour en images](00-Tour-Plateforme/README.md). Essayez de retrouver la phrase que le site affichera à coup sûr avant le premier échange.
- **Pour intégrer un assistant**, suivez [une question de lecteur](#du-catalogue-à-la-réponse) jusqu’au moteur, puis [une fiche de lecture](#le-travail-du-comité) jusqu’à sa destination. Les carnets ont conservé les réponses de l’API.
- **Pour vérifier une installation**, commencez par [le réglage qui change à la visite](#une-visite-qui-modifie-le-site). Refaites la chronologie avant de lire l’état final.
- **Pour choisir une plateforme**, partez de [la décision de publier](#le-choix-de-la-plateforme). Déterminez où se trouvent déjà les documents et qui décide de leur diffusion.

## Parcours principal — De la découverte à l’expérimentation

| # | Notebook ou série | Ce qu'on y apprend | Public | Pour approfondir |
|---|---|---|---|---|
| 01 | [Tour de la plateforme](00-Tour-Plateforme/README.md) | Reconnaître le profil qui accueille le lecteur et distinguer le message préparé du texte en cours de génération. | Découverte | [Retrouver la source](#du-catalogue-à-la-réponse) |
| 02 | [Architecture](01-Architecture/README.md) | Suivre une question depuis la page WordPress jusqu’au modèle affecté à la conversation. | Découverte | [Carte des modules](01-Architecture/architecture-en-modules.md) |
| 03 | [Maison Valmont](instance-jetable/README.md) | Préparer un site local et reconnaître les accès nécessaires au visiteur, au carnet et à l’administration. | Atelier | [Choisir son équipement](#installation-et-prérequis) |
| 04 | [Les fonctionnalités par l’API](03-Functional/README.md) | Configurer un assistant, vérifier si l’auteur peut déposer un texte et suivre le travail d’un agent sur un brouillon. | Licence | [Le comité de lecture](#le-travail-du-comité) |
| 05 | [Les réglages dans le navigateur](05-Playwright-AI-Engine/README.md) | Reconstituer deux écritures concurrentes depuis les événements enregistrés par Playwright. | Licence et master | [La chronologie](#une-visite-qui-modifie-le-site) |
| 06 | [Sécurité des supports et conformité visuelle](06-Securite-et-Methode/README.md) | Vérifier les informations que révèle une capture et mesurer la lisibilité d’une page après publication. | Intégration et relecture | [La page publiée](#la-dernière-relecture) |

## Approfondissements — Licence et master

### Du catalogue à la réponse

Dans la visite, rapprochez l’aperçu du chatbot et la page publique. L’éditeur présente d’abord le profil *Default*. Le lecteur rencontre *Valmont*. Le code court inséré dans la page désigne le profil à charger. La salutation en français permet de le reconnaître. Vous pouvez la retrouver mot pour mot dans le champ `startSentence` du [script de préparation](instance-jetable/seed-valmont.php).

Sur la dernière image, la réponse s’interrompt au milieu d’une phrase et l’indicateur de génération reste visible. À elle seule, la capture vous donne le début du texte affiché. Pour en connaître la provenance, revenez au script. Le profil de départ a `contentAware` à `false` et `embeddingsEnvId` vide. Il ne demande ni le contenu de la page courante ni la consultation d’un index du catalogue. Qu’un modèle sache associer une maison d’édition à des romans devient une explication plausible de sa réponse.

Le [premier carnet](03-Functional/03-5-Multi-Provider/presenter-ai-engine-par-son-api.ipynb) offre un autre point d’observation. WordPress renvoie bien le nom de la maison. Le modèle sollicité ensuite demande des précisions. Avant de comparer la qualité des réponses, il faudrait établir que les deux essais ont adressé la même question au même moteur avec les mêmes informations. La [carte de l’extension](01-Architecture/README.md) aide à retrouver chaque choix. Un environnement indique comment joindre un service. L’affectation des usages indique quel modèle doit répondre au chat, lire une image ou calculer des vecteurs.

Pour construire une expérience plus décisive, inventez une collection dont le nom évoque la poésie alors qu’elle ne publie que des guides de mécanique. Préparez une fiche indiquant son domaine et la référence d’un titre. Posez la même question avec et sans cette fiche. Quand le modèle cite le bon titre, que faudrait-il encore vérifier pour savoir si le site aurait su retrouver la fiche tout seul ?

Les [carnets de recherche documentaire](03-Functional/03-3-RAG-et-Embeddings/README.md) isolent cette étape. Sur l’édition gratuite étudiée, les réglages mentionnent des environnements de vecteurs. L’API observée ne fournit pas les opérations d’indexation et de recherche nécessaires à l’essai complet. Le travail sur corpus synthétique permet néanmoins de comparer les découpages et de vérifier qu’une recherche publique reste dans le fonds autorisé.

### Le travail du comité

Dans la maison décrite par [l’étude éditoriale](04-Cas-Usage-livresagites/livresagites-parcours.md), les manuscrits arrivent par un formulaire. L’assistant de rédaction sert surtout à préparer les pages de présentation et les notices du catalogue. Pour savoir où l’automatisation serait utile, commencez donc par demander à l’équipe quel texte elle travaille et dans quel écran elle le fait.

Reprenez les mêmes questions sur Valmont. Au rang 3 du parcours par l’API, le [formulaire publié](03-Functional/03-2-Forms/README.md) affiche trois paragraphes de consignes. Le fragment HTML livré au visiteur ne contient pourtant aucune balise `<input>`. Où l’auteur pourrait-il saisir son adresse ? Dans une maquette séparée, hors ligne, on peut explorer les champs conditionnels et suivre le chemin d’un poème et celui d’un roman déjà édité. On découvre ainsi à quel endroit une demande de synthèse aurait un sens et dans quels cas elle n’aurait même pas lieu.

Une fois le manuscrit reçu, l’équipe peut souhaiter préparer une fiche pour le comité. Comparez alors deux consignes adressées à un agent. « Enregistre la fiche dans le dossier du comité. » « Publie la recension sur le site. » Le nom du livre pourrait être identique dans les deux cas. Qu’est-ce qui, dans les outils disponibles, traduit la différence de responsabilité ?

Avec le *Model Context Protocol* (MCP), WordPress peut proposer des outils à un client extérieur. Un assistant du site peut aussi utiliser des outils offerts par d’autres serveurs. Ce sont deux réglages distincts. Dans [l’expérience à deux serveurs](03-Functional/03-4-MCP-Server/README.md), le client du carnet rassemble les outils du site et ceux d’un serveur de fichiers. Il peut ainsi relever quelle destination les modèles choisissent avant toute écriture. Pour établir ce qui a réellement été enregistré, on suit séparément un brouillon et un fichier jusqu’à leur relecture.

L’installation de terrain enrichit le catalogue avec des opérations propres à l’édition. Imaginez une opération « transmettre un avis au comité ». Quels renseignements devrait-elle exiger ? À qui permettrait-elle de lire l’avis ? Pourriez-vous la proposer à un lecteur extérieur sans lui donner le droit de publier une page ? Les [règles de délégation](../cadrer-les-agents.md) aident à séparer ce que l’on demande à l’assistant de ce que le site autorise.

### Une visite qui modifie le site

Après le premier atelier, le responsable du site vous demande si le réglage de l’espace de travail a bien été enregistré. Dans [le carnet Playwright](05-Playwright-AI-Engine/00-Parcours-QA-AI-Engine.ipynb), le script active `module_workspace` et le relit aussitôt. La valeur est bien `True`. Une personne ouvre la page de réglages pour s’en assurer. Elle ne clique sur aucun bouton. Pourquoi le script retrouve-t-il ensuite `False` ?

Reconstituez la scène du point de vue du navigateur. Les temps sont comptés depuis la première requête de mise à jour lors de l’essai chronométré.

| Temps | Événement |
|---|---|
| 0 ms | La page envoie la valeur active. |
| 69 ms | Elle envoie la valeur inactive. |
| 201 ms | La première réponse arrive avec le statut HTTP 200. |
| 203 ms | La seconde arrive avec le même statut. |

Pendant 132 millisecondes, le navigateur attend les deux réponses à la fois. Il est donc possible d’établir que les requêtes se chevauchent. L’ordre dans lequel les réponses lui reviennent laisse incertain l’ordre des écritures en base. C’est la relecture du réglage qui tranche pour cet essai.

Pourquoi s’intéresser aux options voisines ? Lors de [l’affectation des moteurs](03-Functional/03-5-Multi-Provider/brancher-plusieurs-providers-par-l-api.ipynb), une mise à jour partielle a laissé intact le nombre de clés et fait disparaître un environnement. La route remplace un document de configuration entier. Dans le carnet Playwright, la vérification finale porte sur les six modules attendus par le script de préparation. Pour établir que tout est revenu à l’état initial, quel document auriez-vous voulu conserver ?

### La dernière relecture

Supposons que la maison ait publié sa page de présentation. Le serveur répond, le texte est présent et le lecteur peut suivre un lien. Toutes les pages du [carnet de conformité visuelle](06-Securite-et-Methode/auditer-la-conformite-visuelle.ipynb) passent cette vérification. Pour trouver le problème de la page *Présentation*, il faut laisser le navigateur appliquer les styles.

Le doré prévu pour les accents de la charte a servi à composer un paragraphe sur fond blanc. Son rapport de contraste est de **2,24**. Pour du texte courant, le [critère de contraste minimal des WCAG](https://www.w3.org/TR/WCAG22/#contrast-minimum) demande 4,5 au niveau AA. Le vert profond de la maison atteint 9,72 sur le même fond. L’équipe avait donc déjà dans sa palette une autre couleur pour ce texte.

Sur *Nouveautés*, le texte se lit bien mais une couleur étrangère à la charte s’est glissée dans la page. Sur *Lettre*, le lien d’abonnement existe mais son apparence le rend difficile à reconnaître comme bouton. Essayez de prédire lequel de ces défauts échapperait à une vérification qui ne lirait que les couleurs de texte. Le tableau des résultats permet de corriger votre prédiction, colonne par colonne.

## Installation et prérequis

*Tous niveaux.*

Les captures, les sorties des carnets et les études se lisent sans installation. Pour manipuler le site, suivez le [montage de Maison Valmont](instance-jetable/README.md) dans un environnement local isolé. Les observations des ateliers correspondent à l’édition gratuite d’AI Engine 3.7.0. Les droits et le comportement de l’interface peuvent évoluer.

| Pour refaire un essai | Ce qu’il faut préparer |
|---|---|
| Interroger le site | Docker Compose, WordPress et le fichier local `instance-jetable/.env`. Limitez l’écoute à la machine de travail. Utilisez Python 3.10 ou plus récent avec `requests` et `python-dotenv` dans le noyau Jupyter. |
| Obtenir une réponse | Un moteur accessible depuis WordPress. Le modèle fonctionne dans un service séparé. Pour la vision ou les vecteurs, vérifiez l’usage correspondant. Le [gabarit de la série](.env.example) décrit aussi les accès directs de certains bancs d’essai. |
| Observer une page | Playwright et Chromium pour les expériences de navigateur. Les carnets sur les réglages et la conformité visuelle se passent de modèle de langage. Pour la visite, créez la page *Assistant* avec le code court du profil Valmont. |

Les carnets modifient des réglages et peuvent créer des pages publiques sur l’instance d’essai. Réservez ces manipulations au site jetable. Le mot de passe d’application des carnets et le mot de passe de session du navigateur servent à des usages différents. Conservez-les hors du dépôt. Le script de capture modifie lui-même un réglage. Vérifiez l’état du site avant et après la visite.

Pour partager vos résultats, utilisez des données fictives et inspectez les sorties ainsi que les bords des captures. Une clé masquée peut laisser une adresse privée parfaitement lisible à côté. La [méthode de publication](06-Securite-et-Methode/README.md) précise comment décrire une installation réelle sans en diffuser les écrans.

## Pour aller plus loin — Recherche

### Le choix de la plateforme

Le [comparatif avec Open WebUI](02-Comparatif/comparatif-owui-vs-ai-engine.md) rapproche les fonctions documentées en août 2026. Pour l’appliquer à votre projet, tracez le parcours de deux documents, la notice publique d’un livre et l’avis confidentiel du comité. Indiquez où chacun est créé, qui peut le rechercher, qui peut le modifier et comment il quitte cet espace.

Si l’équipe prépare déjà ses pages dans WordPress, elle peut vouloir conserver ses rôles et son circuit de publication. Si elle cherche un espace de conversation pour plusieurs projets, elle peut préférer un service autonome. Si elle choisit les deux, où contrôle-t-elle le passage d’un extrait du dossier interne vers le site ? Le comparatif aide à formuler ces choix. Pour estimer les coûts et les délais, il vous faudra encore mesurer les usages de l’équipe avec les modèles retenus.

### Refaire l’expérience avec un témoin

Dans les cinq répétitions consignées par le carnet Playwright, l’ouverture de la page s’accompagne chaque fois de la désactivation du réglage. Quelle part de ce résultat attribuer à la visite elle-même ? Préparez deux séries d’essais sur des états initiaux identiques. Dans la première, ouvrez la page. Dans la seconde, laissez passer le même temps sans l’ouvrir. Alternez l’ordre des essais et relevez les valeurs avant et après, les écritures observées et la durée de chaque attente.

Si la valeur change dans les deux séries, que chercherez-vous dans les journaux ? Si elle ne change qu’après la visite, que faudra-t-il encore observer pour expliquer le mécanisme ? Ce protocole donne une autre raison de garder les deux réponses sur Maison Valmont. Pour savoir ce que l’assistant doit au catalogue, il faut lui donner l’occasion de répondre aussi quand le livre n’y figure pas.

## Ressources — Tous niveaux

- [Fiche publique d’AI Engine](https://wordpress.org/plugins/ai-engine/) et [spécification MCP](https://modelcontextprotocol.io/) pour retrouver la version et les interfaces étudiées.
- [Différencier plusieurs assistants](../differencier-les-assistants.ipynb) pour mesurer l’effet d’un changement de consignes.
- [Tests de bout en bout pour Open WebUI](../Open-WebUI/Playwright-OWUI/README.md) et [Quand la vérification est verte et le système est cassé](../../../../docs/reference/verification-verte-systeme-casse.md) pour comparer les méthodes de contrôle.
