# AI Engine dans WordPress — Du premier écran à la première réponse

[← AI Engine](../README.md) · [Plateformes conversationnelles](../../README.md) · [IA générative](../../../README.md) · [Tour d’Open WebUI](../../Open-WebUI/00-Tour-Plateforme/README.md)

« Quels genres la maison publie-t-elle ? » Sur le site de Maison Valmont, le chatbot se met à énumérer des romans, des essais et des recueils de poésie. La maison d’édition est fictive. Où l’assistant a-t-il trouvé son catalogue ?

Pour répondre, nous allons remonter de la page publique à l’éditeur du chatbot. Vous verrez où se choisissent le message de bienvenue, le modèle et les sources de contexte. Au retour sur le site, vous pourrez distinguer ce que la page affiche, ce que le modèle produit et ce qu’il faudrait encore vérifier auprès d’une source.

Cette visite de l’extension AI Engine s’adresse à qui administre un site WordPress ou découvre les assistants conversationnels. Les captures suffisent pour la suivre, sans compte, sans installation et sans programmation.

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture).

- **Vous découvrez l’interface.** Parcourez les écrans dans l’ordre ou ouvrez directement la [page de l’assistant](#11--page-assistant).
- **Vous préparez votre propre site de démonstration.** Suivez le même profil dans [l’éditeur](#3--éditeur-de-chatbots), les [réglages du moteur](#5--environnements-par-défaut) et la page publiée.
- **Vous voulez contrôler les réponses.** Lisez les [conditions de capture](#installation--rejouer-la-visite) et imaginez une question à laquelle seul un document de référence permettrait de répondre.

## Parcours principal — Découverte

| Étape | Écrans | Ce qu'on y apprend |
|---|---|---|
| Repérer les fonctions | [Tableau de bord](#1--tableau-de-bord) · [Modules](#2--catalogue-des-modules) | Lire un avertissement et distinguer un module proposé d’un module actif. |
| Choisir un interlocuteur | [Éditeur](#3--éditeur-de-chatbots) · [Aperçu](#4--aperçu-du-chatbot) | Identifier le profil sélectionné et retrouver son message d’accueil. |
| Choisir le moteur | [Environnements](#5--environnements-par-défaut) · [Playground](#6--playground) | Distinguer une connexion enregistrée du modèle affecté à un usage. |
| Travailler dans l’administration | [Workspace](#7--workspace) · [Texte](#8--générateur-de-contenu) · [Images](#9--générateur-dimages) | Repérer les espaces de travail et les actions qui lanceraient une génération. |
| Passer côté visiteur | [Accueil](#10--accueil-public) · [Assistant](#11--page-assistant) · [Conversation](#12--conversation-en-cours) | Distinguer la page, l’accueil préécrit et la réponse en cours de génération. |

## Approfondissements — Visite guidée

### 1 — Tableau de bord

Dans l’administration WordPress, ouvrez **AI Engine**, puis **Dashboard**. L’assistant de configuration reconnaît un environnement. Juste à côté, un avertissement orange indique que l’usage *Fast* attend encore un environnement ou un modèle. Ces deux indications peuvent être vraies ensemble. Un même site peut confier le dialogue et les tâches rapides à des modèles différents.

![Dashboard avec l’assistant de configuration à gauche, un environnement déclaré, une alerte sur Fast et un graphique d’activité à droite.](assets/tour-01-tableau-de-bord.png)

### 2 — Catalogue des modules

Dans **Modules**, suivez d’abord la colonne de gauche. *Chatbot* est coché et *Knowledge* porte la mention Pro. La possibilité de dialoguer et celle de rechercher dans les articles du site se règlent séparément. À droite, *MCP* et *Public API* sont cochés. La [carte de l’architecture](../01-Architecture/README.md) explique à quels clients ces fonctions s’adressent.

![Modules répartis entre Chatbots & Knowledge et MCP & Agents, avec des cases actives, vides ou grisées.](assets/tour-02-modules.png)

### 3 — Éditeur de chatbots

L’onglet **Chatbots** présente plusieurs profils. Lequel est ouvert ? Le fond blanc de l’onglet *Default*, le code court en haut et la salutation en anglais donnent la même réponse. *Valmont* et *Comité de lecture* figurent aussi dans la liste. Sélectionnez le profil qui vous intéresse avant de copier son code court (*shortcode*), le fragment que WordPress remplacera par le chatbot dans la page.

![Profil Default sélectionné, onglets Valmont et Comité de lecture à côté, réglages repliés à gauche et conversation à droite.](assets/tour-03-chatbots.png)

### 4 — Aperçu du chatbot

L’aperçu permet de juger l’apparence de la fenêtre et la lisibilité du premier message. Remarquez que le texte est déjà là alors que personne n’a posé de question. Vous pouvez faire le même essai sur la page publiée pour voir ce que le thème WordPress change au rendu.

![Aperçu du chatbot dans l’éditeur, avec salutation initiale et champ de saisie vide.](assets/tour-04-chatbots-apercu.png)

### 5 — Environnements par défaut

Dans **Settings**, repérez *Default Environments for AI*. Les onglets séparent notamment la conversation générale, la vision, la création d’images et la production de vecteurs. Sur cet écran, un environnement est sélectionné, le champ *Model* indique *None* et la liste des modèles disponibles est vide. Avant de modifier les consignes du chatbot, vérifiez quel moteur doit recevoir la demande.

[Ouvrir la capture des environnements](assets/tour-05-environnements-defaut.png). La clé apparaît sous forme de points, mais une adresse de réseau privé reste visible. Utilisez vos propres réglages pour l’atelier et contrôlez toutes les zones de l’écran avant de partager une capture.

### 6 — Playground

Le **Playground** permet d’essayer une consigne depuis l’administration. Une fois le modèle disponible, posez la question sur les genres publiés. Conservez la réponse et les paramètres de génération pour pouvoir refaire l’essai sur la page publique. Dans la capture, la zone de saisie est encore vide.

![Playground avant l’envoi, avec sélecteurs, zone de saisie, réglage de température et bouton Generate.](assets/tour-06-playground.png)

### 7 — Workspace

**Workspace** réserve toute la page à la conversation dans l’administration. Le script de visite a modifié le réglage de ce module pour la capture. Le fait que l’écran se soit ouvert sur l’instance de démonstration ne garantit ni les droits associés à votre édition ni la disponibilité des fonctions avancées. Vous pouvez poursuivre la visite sans cet espace.

![Espace de conversation sombre avec navigation latérale, sélecteur de modèle et champ de saisie.](assets/tour-07-workspace.png)

### 8 — Générateur de contenu

Imaginez que vous prépariez un billet sur la rentrée littéraire. Le générateur vous demande de préciser la langue, le type de publication et la structure du texte. Cherchez à quel moment vous pourriez relire un brouillon. Ici, on en est encore au choix des paramètres.

![Formulaire de préparation du texte avec choix de langue, de type de publication, de sections et de paragraphes.](assets/tour-08-generateur-contenu.png)

### 9 — Générateur d’images

Pour illustrer le billet, il faudrait aussi un modèle capable de produire des images. L’onglet **Create** montre où décrire la scène. Le panneau des résultats est vide. L’essai de conversation ne vous a donc encore rien appris sur le fonctionnement de ce générateur.

![Générateur d’images avec champ de description et panneau No images yet.](assets/tour-09-generateur-images.png)

### 10 — Accueil public

Le navigateur ouvre maintenant un contexte vierge. Le menu public remplace les commandes d’administration et l’article de bienvenue de WordPress est encore visible. Suivez le lien *Assistant*. Les autres entrées du menu reflètent l’état du site au moment de la visite et peuvent manquer sur une installation neuve.

![Accueil de Maison Valmont avec navigation publique et article Hello world!, sans barre d’administration.](assets/tour-10-accueil-visiteur.png)

### 11 — Page Assistant

La salutation est cette fois en français et nomme Maison Valmont. Vous pouvez la retrouver telle quelle dans le [script de préparation](../instance-jetable/seed-valmont.php), au champ `startSentence`. L’auteur du site a écrit cette phrase à l’avance. La prochaine sera produite en réponse à une question.

![Page Assistant de Maison Valmont avec la salutation en français du profil Valmont et la zone de saisie.](assets/tour-11-assistant.png)

### 12 — Conversation en cours

Le visiteur demande quels genres la maison publie. La réponse évoque notamment les romans contemporains et les essais. Lisez jusqu’au bout de l’image. Le texte s’arrête sur « Chaque ouvrage est » et un indicateur d’attente reste visible. La capture montre une réponse **en cours**.

![Question sur les genres publiés, début de réponse en français et indicateur de génération encore actif.](assets/tour-12-conversation.png)

Revenez à la question de départ. Le profil de départ contient une salutation et des consignes de style. Il n’inclut aucun catalogue éditorial et ne sélectionne aucun environnement documentaire. La précision apparente de la réponse appelle donc une vérification.

## Installation — Rejouer la visite

Pour observer les écrans vous-même, préparez l’[instance jetable](../instance-jetable/README.md) avec des données fictives. Publiez une page *Assistant* accessible à `/assistant/` avec le code court du profil *Valmont*. Vérifiez dans une fenêtre privée que la page s’ouvre et que le modèle répond. Le script de préparation crée le profil. La création de cette page reste à votre charge.

Le [script Playwright](capturer-le-tour.py) lit `VALMONT_BASE_URL`, `VALMONT_ADMIN_USER` et **`VALMONT_ADMIN_SESSION_PASSWORD`** dans `../instance-jetable/.env`. Ajoutez cette dernière variable au gabarit local avec le mot de passe de connexion à l’administration. Le mot de passe d’application des carnets sert à un autre usage. Le lecteur du script découpe les lignes au premier signe égal et conserve les guillemets éventuels.

Pour refaire la visite, ouvrez manuellement les écrans accessibles dans votre édition. Réservez Workspace aux installations qui y donnent droit. Le script d’origine est fourni comme trace du protocole. Il utilise Playwright et Chromium, remplace les images du dossier `assets/` et modifie un réglage de Workspace avant de photographier cet écran en premier. Il ne vérifie pas le rétablissement du réglage initial. Il ferme ensuite le contexte d’administration avant d’ouvrir le contexte visiteur et vérifie que la barre d’administration est absente. Pour le dernier écran, il attend une réplique supplémentaire de plus de 40 caractères, puis marque une courte pause. Un texte long peut toujours être en cours de génération. Vérifiez le dernier mot, les réglages de l’instance et les informations visibles avant de conserver les images.

## Pour aller plus loin — Recherche

Écrivez une fiche de catalogue fictive avec un genre inhabituel et une référence inventée. Posez la même question sans la fiche, puis en la donnant explicitement dans le contexte. Répétez les essais et relevez séparément la présence de la référence et les affirmations sans source. Le [parcours sur la recherche documentaire](../03-Functional/03-3-RAG-et-Embeddings/README.md) propose des moyens de tester la sélection des passages utiles.

## Ressources — Tous niveaux

- [Premier contact avec l’API](../03-Functional/03-5-Multi-Provider/presenter-ai-engine-par-son-api.ipynb) pour retrouver le site et les profils depuis un carnet.
- [Conversation côté visiteur](../03-Functional/03-1-Chatbots/parler-au-chatbot-en-visiteur-par-l-api.ipynb) pour suivre une requête depuis la page publique.
- [Visite d’Open WebUI](../../Open-WebUI/00-Tour-Plateforme/README.md) pour comparer les interfaces.
