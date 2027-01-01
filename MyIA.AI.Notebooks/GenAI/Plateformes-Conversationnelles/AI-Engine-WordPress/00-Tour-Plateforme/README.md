# Tour de la plateforme AI Engine

[← AI-Engine-WordPress](../README.md) | [← Plateformes conversationnelles](../../README.md) | [← Documentation GenAI](../../../README.md) | [Tour Open WebUI](../../Open-WebUI/00-Tour-Plateforme/README.md)

« Quels genres la maison publie-t-elle ? » Sur le site de Maison Valmont, le chatbot se met à énumérer des romans, des essais et des recueils de poésie. La maison d’édition est fictive. Où l’assistant a-t-il trouvé son catalogue ?

> **Parcours découverte.** Ce tour guidé présente, écran par écran, *à quoi
> ressemble AI Engine et comment on s'en sert depuis son interface
> d'administration*. Il est le pendant « interface » de la série
> **[AI Engine par son API](../README.md)**, qui pilote la même plateforme
> par requêtes REST : ici on apprend à se servir de l'outil à la souris ;
> là-bas on apprend à l'automatiser.

Pour répondre, nous allons remonter de la page publique à l’éditeur du chatbot. Vous verrez où se choisissent le message de bienvenue, le modèle et les sources de contexte. Au retour sur le site, vous pourrez distinguer ce que la page affiche, ce que le modèle produit et ce qu’il faudrait encore vérifier auprès d’une source.

---

## À qui s'adresse ce tour ?

À toute personne qui découvre AI Engine : administrateur·rice d'un site
WordPress qui envisage d'y ajouter une couche GenAI, étudiant·e d'un cours
qui va travailler sur l'extension, ou curieux·se qui veut voir l'interface
avant de lire le code. Aucun prérequis technique : le tour se lit comme une
visite, captures à l'appui.

Cette visite de l’extension AI Engine s’adresse à qui administre un site WordPress ou découvre les assistants conversationnels. Les captures suffisent pour la suivre, sans compte, sans installation et sans programmation.

## Comment lire ce tour

Chaque section suit le même rythme :

1. **Ce que c'est** — la fonctionnalité en deux phrases.
2. **Ce qu'on y voit** — ce que montre la capture.
3. **Capture** — une image de l'interface réelle.

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture).

- **Vous découvrez l’interface.** Parcourez les écrans dans l’ordre ou ouvrez directement la [page de l’assistant](#11--page-assistant).
- **Vous préparez votre propre site de démonstration.** Suivez le même profil dans [l’éditeur](#3--éditeur-de-chatbots), les [réglages du moteur](#5--environnements-par-défaut) et la page publiée.
- **Vous voulez contrôler les réponses.** Lisez les [conditions de capture](#installation--rejouer-la-visite) et imaginez une question à laquelle seul un document de référence permettrait de répondre.

> **Note sur les captures.** Les 12 images de ce tour sont produites de
> façon **reproductible** par un script Playwright
> ([`capturer-le-tour.py`](capturer-le-tour.py)) exécuté contre l'
> **[instance jetable « Maison Valmont »](../instance-jetable/README.md)** :
> une installation WordPress Docker locale, 100 % synthétique (maison
> d'édition fictive), branchée sur un LLM local. Aucune donnée réelle n'y
> figure, et aucune capture ne montre de clé d'API ni de mot de passe.
> Le script rejoue le tour complet en une commande : c'est la garantie que
> les images suivent l'interface, pas l'inverse.

> **Note d'honnêteté sur la licence.** L'instance tourne en AI Engine
> **version gratuite** (téléchargée depuis wordpress.org). Le module
> *Workspace* (étape 7) est réservé à la licence Pro : pour pouvoir le
> montrer, le script active le module par l'API REST juste avant la visite,
> puis les étapes suivantes le désactivent — l'instance retrouve son état
> Free habituel. Les 11 autres captures ne montrent que la version gratuite.

---

## Sommaire

| # | Section | Ce qu'on y découvre |
|---|---------|---------------------|
| 1 | [Tableau de bord](#1--tableau-de-bord) | L'écran d'accueil du plugin, étapes de prise en main |
| 2 | [Catalogue des modules](#2--catalogue-des-modules) | Les familles de fonctionnalités, gratuites et Pro |
| 3 | [Éditeur de chatbots](#3--éditeur-de-chatbots) | Où l'on configure un chatbot : AI, apparence, contexte |
| 4 | [Aperçu live du chatbot](#4--aperçu-live-du-chatbot) | Le chatbot testé sans quitter l'éditeur |
| 5 | [Environnements par défaut](#5--environnements-par-défaut) | Les 7 usages types prêts à l'emploi (chat, images,…) |
| 6 | [Playground](#6--playground) | Le banc d'essai de prompts de l'admin |
| 7 | [Workspace *(Pro)*](#7--workspace-pro) | Le chat plein écran dans l'admin |
| 8 | [Générateur de contenu](#8--générateur-de-contenu) | Rédiger un article assisté par IA |
| 9 | [Générateur d'images](#9--générateur-dimages) | Produire des visuels depuis un prompt |
| 10 | [Accueil public](#10--accueil-public) | Ce que voit un visiteur du site |
| 11 | [Page Assistant](#11--page-assistant) | Le chatbot intégré au site par shortcode |
| 12 | [Conversation réelle](#12--conversation-réelle) | Une vraie question, une vraie réponse du modèle local |

## Parcours principal — Découverte

| Étape | Écrans | Ce qu'on y apprend |
|---|---|---|
| Repérer les fonctions | [Tableau de bord](#1--tableau-de-bord) · [Modules](#2--catalogue-des-modules) | Lire un avertissement et distinguer un module proposé d’un module actif. |
| Choisir un interlocuteur | [Éditeur](#3--éditeur-de-chatbots) · [Aperçu](#4--aperçu-live-du-chatbot) | Identifier le profil sélectionné et retrouver son message d’accueil. |
| Choisir le moteur | [Environnements](#5--environnements-par-défaut) · [Playground](#6--playground) | Distinguer une connexion enregistrée du modèle affecté à un usage. |
| Travailler dans l’administration | [Workspace](#7--workspace-pro) · [Texte](#8--générateur-de-contenu) · [Images](#9--générateur-dimages) | Repérer les espaces de travail et les actions qui lanceraient une génération. |
| Passer côté visiteur | [Accueil](#10--accueil-public) · [Assistant](#11--page-assistant) · [Conversation](#12--conversation-réelle) | Distinguer la page, l’accueil préécrit et la réponse affichée. |

---

## 1 — Tableau de bord

**Ce que c'est.** Le point d'entrée de l'extension dans l'admin WordPress :
onglet *AI Engine → Dashboard*. Il résume l'état du plugin et guide les
premiers réglages.

**Ce qu'on y voit.** La page de bienvenue du plugin, son menu latéral
d'onglets, et le fil des étapes de prise en main.

![Capture de l'onglet Dashboard d'AI Engine dans l'admin WordPress : menu du plugin à gauche (Dashboard, Modules, Chatbots, Settings), zone principale avec les étapes de prise en main de l'extension.](assets/tour-01-tableau-de-bord.png)

Dans l’administration WordPress, ouvrez **AI Engine**, puis **Dashboard**. L’assistant de configuration reconnaît un environnement. Juste à côté, un avertissement orange indique que l’usage *Fast* attend encore un environnement ou un modèle. Ces deux indications peuvent être vraies ensemble. Un même site peut confier le dialogue et les tâches rapides à des modèles différents.

*Détail de la capture : Dashboard avec l’assistant de configuration à gauche, un environnement déclaré, une alerte sur Fast et un graphique d’activité à droite.*

## 2 — Catalogue des modules

**Ce que c'est.** L'onglet *Modules* liste toutes les briques fonctionnelles
de l'extension, organisées par familles (chatbots, formes, statistiques,…),
chacune activable d'un clic — certaines marquées **Pro**.

**Ce qu'on y voit.** La grille des modules avec leurs interrupteurs
d'activation et leurs mentions Free / Pro.

![Capture de l'onglet Modules d'AI Engine : grille des modules de l'extension, chacun avec son interrupteur, les modules Pro signalés comme tels.](assets/tour-02-modules.png)

Dans **Modules**, suivez d’abord la colonne de gauche. *Chatbot* est coché et *Knowledge* porte la mention Pro. La possibilité de dialoguer et celle de rechercher dans les articles du site se règlent séparément. À droite, *MCP* et *Public API* sont cochés. La [carte de l’architecture](../01-Architecture/README.md) explique à quels clients ces fonctions s’adressent.

*Détail de la capture : Modules répartis entre Chatbots & Knowledge et MCP & Agents, avec des cases actives, vides ou grisées.*

## 3 — Éditeur de chatbots

**Ce que c'est.** L'onglet *Chatbots* : c'est ici que l'on crée et configure
un assistant — nom, modèle, *system prompt*, apparence de la fenêtre de
discussion.

**Ce qu'on y voit.** La liste des chatbots de l'instance — dont « valmont »,
créé par le script de peuplement — et le panneau de réglages du chatbot
sélectionné.

![Capture de l'onglet Chatbots d'AI Engine : liste des chatbots de l'instance (dont « valmont », créé par le seed) et réglages du chatbot sélectionné (modèle, invite système, apparence).](assets/tour-03-chatbots.png)

L’onglet **Chatbots** présente plusieurs profils. Lequel est ouvert ? Le fond blanc de l’onglet *Default*, le code court en haut et la salutation en anglais donnent la même réponse. *Valmont* et *Comité de lecture* figurent aussi dans la liste. Sélectionnez le profil qui vous intéresse avant de copier son code court (*shortcode*), le fragment que WordPress remplacera par le chatbot dans la page.

*Détail de la capture : Profil Default sélectionné, onglets Valmont et Comité de lecture à côté, réglages repliés à gauche et conversation à droite.*

## 4 — Aperçu live du chatbot

**Ce que c'est.** L'éditeur embarque une prévisualisation du chatbot tel
qu'il apparaîtra aux visiteurs : on ajuste un réglage, on voit l'effet
immédiatement.

**Ce qu'on y voit.** La fenêtre de discussion du chatbot, rendue en bas de
l'éditeur, telle que la verra un visiteur.

![Capture de l'aperçu live intégré en bas de l'éditeur de chatbots : la fenêtre de discussion telle qu'elle apparaîtra aux visiteurs.](assets/tour-04-chatbots-apercu.png)

L’aperçu permet de juger l’apparence de la fenêtre et la lisibilité du premier message. Remarquez que le texte est déjà là alors que personne n’a posé de question. Vous pouvez faire le même essai sur la page publiée pour voir ce que le thème WordPress change au rendu.

*Détail de la capture : Aperçu du chatbot dans l’éditeur, avec salutation initiale et champ de saisie vide.*

## 5 — Environnements par défaut

**Ce que c'est.** L'onglet *Settings* définit les « environnements » : un
environnement décrit un serveur de modèles (URL + clé) et à quel usage il
répond. AI Engine en préremplit sept — chat, images, transcription, etc. —
qu'il suffit de pointer vers son propre serveur.

**Ce qu'on y voit.** La section *Default Environments for AI* et sa grille
d'usages types, avec en haut du cadre la carte *Environments for AI* qui
porte les identifiants du serveur de modèles. Cette carte est visible, et ce
n'est pas un oubli : le champ **API Key** est de type mot de passe — le
navigateur l'affiche en points, il ne rend jamais sa valeur — et l'endpoint
affiché est une **adresse privée non routable** (RFC 1918), déjà présente
ailleurs dans ce dépôt public. Ce qui protège ici, c'est le rendu du champ,
pas le cadrage : le réflexe à retenir pour toute capture future est de
vérifier le **type** du champ qui porte un secret, car un cadrage ne couvre
pas un jour où la même valeur transiterait par un champ texte, un log ou un
toast.

![Capture de la section « Default Environments for AI » dans l'onglet Settings : la grille des sept usages types (chat, images, audio,…), avec en haut du cadre la carte « Environments for AI » dont le champ API Key apparaît en points (type mot de passe) et l'endpoint est une adresse privée non routable.](assets/tour-05-environnements-defaut.png)

Dans **Settings**, repérez *Default Environments for AI*. Les onglets séparent notamment la conversation générale, la vision, la création d’images et la production de vecteurs. Sur cet écran, un environnement est sélectionné, le champ *Model* indique *None* et la liste des modèles disponibles est vide. Avant de modifier les consignes du chatbot, vérifiez quel moteur doit recevoir la demande.

Ouvrir la capture des environnements. La clé apparaît sous forme de points, mais une adresse de réseau privé reste visible. Utilisez vos propres réglages pour l’atelier et contrôlez toutes les zones de l’écran avant de partager une capture.

## 6 — Playground

**Ce que c'est.** Un banc d'essai de prompts dans l'admin (*Tools → AI
Engine*): on choisit un modèle, on tape, on compare — sans écrire la
moindre ligne de code ni toucher au site public.

**Ce qu'on y voit.** L'interface du Playground : sélecteur de modèle, zone
de prompt, réponse.

![Capture du Playground d'AI Engine (menu Tools) : sélecteur d'environnement/modèle, zone de saisie du prompt et zone de réponse.](assets/tour-06-playground.png)

Le **Playground** permet d’essayer une consigne depuis l’administration. Une fois le modèle disponible, posez la question sur les genres publiés. Conservez la réponse et les paramètres de génération pour pouvoir refaire l’essai sur la page publique. Dans la capture, la zone de saisie est encore vide.

*Détail de la capture : Playground avant l’envoi, avec sélecteurs, zone de saisie, réglage de température et bouton Generate.*

## 7 — Workspace *(Pro)*

**Ce que c'est.** Le module *Workspace* ajoute un chat plein écran dans
l'administration — de quoi discuter longuement avec un modèle sans la
fenêtre flottante des chatbots publics. C'est une fonctionnalité **Pro**,
montrée ici activée temporairement par l'API (voir la note de licence
ci-dessus).

**Ce qu'on y voit.** L'interface sombre du Workspace occupant tout
l'écran de l'admin.

![Capture du Workspace AI Engine (chat plein écran dans l'admin WordPress, thème sombre) — module Pro activé temporairement par l'API REST le temps de la capture, comme documenté dans le README.](assets/tour-07-workspace.png)

**Workspace** réserve toute la page à la conversation dans l’administration. Le script de visite a modifié le réglage de ce module pour la capture. Le fait que l’écran se soit ouvert sur l’instance de démonstration ne garantit ni les droits associés à votre édition ni la disponibilité des fonctions avancées. Vous pouvez poursuivre la visite sans cet espace.

*Détail de la capture : Espace de conversation sombre avec navigation latérale, sélecteur de modèle et champ de saisie.*

## 8 — Générateur de contenu

**Ce que c'est.** Le module *Generators* ajoute un outil de rédaction
assistée : on décrit l'article voulu, l'IA en produit un brouillon directement
dans l'éditeur WordPress.

**Ce qu'on y voit.** L'écran du générateur de contenu : formulaire de
description, options, bouton de génération.

![Capture du générateur de contenu d'AI Engine (module Generators) : formulaire décrivant le contenu à produire et options de génération.](assets/tour-08-generateur-contenu.png)

Imaginez que vous prépariez un billet sur la rentrée littéraire. Le générateur vous demande de préciser la langue, le type de publication et la structure du texte. Cherchez à quel moment vous pourriez relire un brouillon. Ici, on en est encore au choix des paramètres.

*Détail de la capture : Formulaire de préparation du texte avec choix de langue, de type de publication, de sections et de paragraphes.*

## 9 — Générateur d'images

**Ce que c'est.** La déclinaison visuelle du générateur : un prompt, une
image produite par le serveur de modèles — toujours sans quitter l'admin.

**Ce qu'on y voit.** L'écran du générateur d'images : zone de prompt et
options.

![Capture du générateur d'images d'AI Engine (module Generators) : zone de saisie du prompt et options de génération d'image.](assets/tour-09-generateur-images.png)

Pour illustrer le billet, il faudrait aussi un modèle capable de produire des images. L’onglet **Create** montre où décrire la scène. Le panneau des résultats est vide. L’essai de conversation ne vous a donc encore rien appris sur le fonctionnement de ce générateur.

*Détail de la capture : Générateur d’images avec champ de description et panneau No images yet.*

## 10 — Accueil public

**Ce que c'est.** Changement de décor : on quitte l'administration pour le
site public. C'est la première page que voit un visiteur de « Maison
Valmont », la maison d'édition fictive qui peuple l'instance.

**Ce qu'on y voit.** L'accueil du site, sans barre d'admin (la capture
vérifie qu'aucune session ne fuite), avec le thème standard de WordPress.

![Capture de la page d'accueil publique de l'instance jetable « Maison Valmont » : site vitrine de la maison d'édition fictive, sans barre d'administration.](assets/tour-10-accueil-visiteur.png)

Le navigateur ouvre maintenant un contexte vierge. Le menu public remplace les commandes d’administration et l’article de bienvenue de WordPress est encore visible. Suivez le lien *Assistant*. Les autres entrées du menu reflètent l’état du site au moment de la visite et peuvent manquer sur une installation neuve.

*Détail de la capture : Accueil de Maison Valmont avec navigation publique et article Hello world!, sans barre d’administration.*

## 11 — Page Assistant

**Ce que c'est.** Le chatbot n'est pas réservé à l'admin : posé dans une page
par shortcode, il apparaît inline au visiteur. C'est la démonstration la plus
courte de « l'IA intégrée au site ».

**Ce qu'on y voit.** La page *Assistant* du site public avec la fenêtre de
discussion du chatbot « valmont » intégrée au contenu.

![Capture de la page « Assistant » du site public : la fenêtre de discussion du chatbot « valmont » insérée dans la page par shortcode.](assets/tour-11-assistant.png)

La salutation est cette fois en français et nomme Maison Valmont. Vous pouvez la retrouver telle quelle dans le [script de préparation](../instance-jetable/seed-valmont.php), au champ `startSentence`. L’auteur du site a écrit cette phrase à l’avance. La prochaine sera produite en réponse à une question.

*Détail de la capture : Page Assistant de Maison Valmont avec la salutation en français du profil Valmont et la zone de saisie.*

## 12 — Conversation réelle

**Ce que c'est.** La preuve que la boucle est complète : un visiteur pose
une question sur les genres publiés par la maison, le modèle local branché
sur l'instance répond — capture prise après l'affichage complet de la
réponse.

**Ce qu'on y voit.** L'échange réel dans la fenêtre de discussion : la
question du visiteur, la réponse du modèle servi localement.

![Capture d'une conversation réelle avec le chatbot « valmont » : question d'un visiteur sur les genres publiés par la maison, réponse complète du modèle local desservi par l'instance.](assets/tour-12-conversation.png)

Le visiteur demande quels genres la maison publie. La réponse évoque notamment les romans contemporains et les essais. Lisez jusqu’au bout de l’image.

Revenez à la question de départ. Le profil de départ contient une salutation et des consignes de style. Il n’inclut aucun catalogue éditorial et ne sélectionne aucun environnement documentaire. La précision apparente de la réponse appelle donc une vérification.

---

## Installation — Rejouer la visite

Pour observer les écrans vous-même, préparez l’[instance jetable](../instance-jetable/README.md) avec des données fictives. Publiez une page *Assistant* accessible à `/assistant/` avec le code court du profil *Valmont*. Vérifiez dans une fenêtre privée que la page s’ouvre et que le modèle répond. Le script de préparation crée le profil. La création de cette page reste à votre charge.

Le [script Playwright](capturer-le-tour.py) lit `VALMONT_BASE_URL`, `VALMONT_ADMIN_USER` et **`VALMONT_ADMIN_SESSION_PASSWORD`** dans `../instance-jetable/.env`. Ajoutez cette dernière variable au gabarit local avec le mot de passe de connexion à l’administration. Le mot de passe d’application des carnets sert à un autre usage. Le lecteur du script découpe les lignes au premier signe égal et conserve les guillemets éventuels.

Réservez Workspace aux installations qui y donnent droit. Le script utilise Playwright et Chromium, remplace les images du dossier `assets/` et modifie un réglage de Workspace avant de photographier cet écran en premier. Il ne vérifie pas le rétablissement du réglage initial. Il ferme ensuite le contexte d’administration avant d’ouvrir le contexte visiteur et vérifie que la barre d’administration est absente. Pour le dernier écran, il attend une réplique supplémentaire de plus de 40 caractères, puis marque une courte pause. Vérifiez le dernier mot, les réglages de l’instance et les informations visibles avant de conserver les images.

## Reproduire les captures

```powershell
# depuis ce dossier, instance jetable démarrée et .env renseigné
# (voir ../instance-jetable/README.md)
python capturer-le-tour.py
```

Le script ouvre une session administrateur pour les étapes 1 à 9, puis un
contexte navigateur vierge (aucune session) pour les étapes 10 à 12 — il
vérifie lui-même qu'aucune barre d'admin ne fuite sur le site public. La
capture 12 attend la réponse complète du modèle avant de déclencher.

## Sécurité — aucun secret dans ce tour

Conformément à la politique du dossier ombrelle : les captures sont
produites contre l'instance jetable « Maison Valmont », peuplée
**exclusivement** de données synthétiques — jamais contre une installation
réelle. La seule interface qui affiche une clé d'API (étape 5) la montre
**masquée par le rendu du champ** — l'input est de type mot de passe, la
valeur ne s'affiche jamais en clair ; l'endpoint visible à côté est une
adresse privée non routable, déjà présente dans ce dépôt. Les identifiants
de l'instance vivent dans un `.env` **non commité** ; seuls les
`*.env.example` documentent les variables attendues.

## Pour aller plus loin — Recherche

Écrivez une fiche de catalogue fictive avec un genre inhabituel et une référence inventée. Posez la même question sans la fiche, puis en la donnant explicitement dans le contexte. Répétez les essais et relevez séparément la présence de la référence et les affirmations sans source. Le [parcours sur la recherche documentaire](../03-Functional/03-3-RAG-et-Embeddings/README.md) propose des moyens de tester la sélection des passages utiles.

## Et ensuite ?

- Pour piloter la même plateforme **par l'API** plutôt qu'à la souris,
  suivre la série **AI Engine par son API**, à partir de
  [`AIEngine-01-Presenter-AI-Engine-Python.ipynb`](../03-Functional/03-5-Multi-Provider/AIEngine-01-Presenter-AI-Engine-Python.ipynb).
- Pour monter l'instance jetable chez soi et rejouer ce tour :
  [`../instance-jetable/README.md`](../instance-jetable/README.md).
- Pour la même visite côté Open WebUI, voir le
  [Tour Open WebUI](../../Open-WebUI/00-Tour-Plateforme/README.md).
- [Conversation côté visiteur](../03-Functional/03-1-Chatbots/AIEngine-06-Parler-au-chatbot-en-visiteur-Python.ipynb) pour suivre une requête depuis la page publique.

---

*Tour de la plateforme AI Engine — parcours découverte. Captures rejouables
via `capturer-le-tour.py` contre l'instance jetable « Maison Valmont »
(AI Engine 3.7.0, licence Free).*
