# Plateformes conversationnelles — De l’atelier d’écriture à la page publique

[↑ IA générative](../README.md) · [Open WebUI](Open-WebUI/README.md) · [AI Engine pour WordPress](AI-Engine-WordPress/README.md)

« Un lecteur m’a dit que mon texte était plat. Par où commencer ? »

À l’atelier d’écriture de Valmont, vous pouvez poser la question à *Style* ou à *Expression*. L’un vous fait écouter le rythme de vos phrases. L’autre vous parle d’une note tenue trop longtemps. Vous passez de l’un à l’autre avec l’impression d’avoir rencontré deux fois le même professeur.

Imaginez maintenant que vous leur confiiez votre manuscrit. Vous aimeriez qu’un comité le relise, qu’un éditeur prépare une notice et qu’un jour les lecteurs puissent la consulter sur le site. Même si les assistants se ressemblent beaucoup, vous avez sans doute un avis assez précis sur celui qui peut lire les commentaires du comité et celui qui peut publier la notice.

**À quoi sert de changer d’assistant ?** La réponse tient pour une part aux mots que le modèle choisit. Elle tient aussi à l’endroit où vous travaillez, aux documents qui accompagnent votre demande et aux opérations que le service accepte d’effectuer en votre nom. C’est ce qu’une plateforme de conversation ajoute à la rencontre entre une question et un modèle.

La médiathèque du carnet et la maison d’édition des ateliers WordPress sont fictives. Nous allons les faire travailler ensemble. Pour suivre un texte depuis la première hésitation de son auteur jusqu’à sa présentation en librairie, il faudra apprendre à lire une conversation, une configuration et un résultat d’expérience.

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture).

- **Vous découvrez les assistants.** Faites les deux visites en images. Cherchez à chaque fois une phrase dont vous pourriez expliquer la présence à l’écran.
- **Vous choisissez un environnement de travail.** Dessinez le trajet d’un manuscrit et de sa notice, puis consultez [le tableau des usages](#où-vit-le-texte).
- **Vous intégrez un outil.** Partez du [passage du brouillon à la publication](#qui-peut-publier). Relevez l’identité qui apparaît à chaque étape.
- **Vous étudiez les réponses du modèle.** Les sorties enregistrées suffisent pour [retrouver les deux professeurs](#reconnaître-une-voix). Une expérience sur quelques mots permet ensuite de mettre la mesure à l’épreuve.

## Parcours principal — De la découverte à l’expérimentation

| # | Notebook ou série | Ce qu'on y apprend | Public | Pour approfondir |
|---|---|---|---|---|
| 01 | [Open WebUI](Open-WebUI/README.md) | Suivre la demande d’un élève dans un espace de conversation autonome. Vérifier la source de la réponse et les droits du groupe. | Découverte | [Visite illustrée](Open-WebUI/00-Tour-Plateforme/README.md) |
| 02 | [AI Engine pour WordPress](AI-Engine-WordPress/README.md) | Suivre le profil d’un assistant depuis le bureau de l’éditeur jusqu’à la page que consulte le public. | Découverte | [Visite de Maison Valmont](AI-Engine-WordPress/00-Tour-Plateforme/README.md) |
| 03 | [Cadrer les agents](cadrer-les-agents.md) | Distinguer ce que la consigne demande, les outils proposés au modèle et les droits contrôlés lors d’un appel. | Licence et intégration | [Piloter le site par l’API](AI-Engine-WordPress/03-Functional/README.md) |
| 04 | [Différencier plusieurs assistants](differencier-les-assistants.ipynb) | Cacher le nom de l’assistant, essayer de le retrouver à partir de ses réponses et interpréter les erreurs. | Licence et master | [Une expérience témoin](#pour-aller-plus-loin--recherche) |

## Approfondissements — Licence et master

### Où vit le texte

Dans le tour d’Open WebUI, un tuteur ajoute une petite leçon au poème qu’on lui a demandé. Dans celui d’AI Engine, un assistant accueille le lecteur au nom de la maison d’édition avant même la première question. La salutation est écrite dans le profil. Pour expliquer la leçon, on voudrait lire la consigne du tuteur et refaire l’essai dans un autre fil.

À présent, le lecteur demande quels livres publie la maison. Le nom de Valmont dans la salutation suffit à donner à la réponse qui suit un air officiel. Dans le profil étudié, la lecture de la page courante est pourtant désactivée et aucun index du catalogue n’est sélectionné. D’où le modèle tiendrait-il sa réponse ?

Inventez un livre dont le titre laisse deviner un tout autre sujet que le sien. Préparez une notice publique et un avis confidentiel du comité. Donnez-leur le même titre et placez dans la notice une référence fictive facile à reconnaître. Voici comment choisir un premier terrain d’essai.

| Travail à accomplir | Point de départ | Ce qu’il faut retrouver |
|---|---|---|
| Discuter le manuscrit dans un groupe de lecture | [Espaces, groupes et documents dans Open WebUI](Open-WebUI/00-Tour-Plateforme/architecture.md) | Le passage qui a servi à la réponse et le groupe qui peut en consulter la source. |
| Aider un visiteur à choisir un livre sur le site | [Architecture de l’extension WordPress](AI-Engine-WordPress/01-Architecture/README.md) | Le profil chargé par la page, le modèle appelé et les informations du catalogue qui lui sont parvenues. |
| Préparer la notice en groupe puis la publier sur le site | [Comparatif des plateformes](AI-Engine-WordPress/02-Comparatif/comparatif-owui-vs-ai-engine.md) | Le texte validé pour le transfert, la personne qui l’approuve et le compte qui le dépose. |

Commencez par poser la question sans fournir de document, puis joignez la notice. Demandez enfin au service de retrouver le livre à partir du titre seul. Réussir avec une fiche jointe laisse encore à éprouver la recherche dans un fonds. L’édition gratuite d’AI Engine étudiée dans les carnets ne fournit pas par son API toutes les opérations nécessaires à cet essai. Les exercices sur corpus synthétique permettent d’en étudier les étapes séparément.

Le comparatif s’appuie sur les fonctions documentées en août 2026. Pour l’appliquer à votre projet, ajoutez à chaque ligne la version envisagée, les droits dont vous disposez et le coût d’une séance avec le modèle choisi.

### Qui peut publier

« Prépare la notice pour le comité. » L’assistant rédige un paragraphe. Vous répondez « Parfait, on la garde ». Où vous attendez-vous à retrouver ce texte demain ?

La [note de conception](cadrer-les-agents.md) distingue l’**intention** exprimée dans la consigne, la **portée** donnée par les outils que voit le modèle et l’**autorité** contrôlée au moment de l’appel. Appliquez cette distinction au verbe *garder*. L’assistant peut proposer de créer un fichier ou un brouillon. Le service destinataire doit encore décider si le compte qui se présente a le droit d’écrire à cet endroit. La lecture d’un avis privé engage déjà la confidentialité du comité, même si elle ne modifie aucun fichier.

Un relevé de la note montre que le catalogue offert à un client extérieur par le protocole MCP est plus large que celui de chacun des assistants du site étudié. Si vous exploitez les deux interfaces, vérifiez l’identité associée à chacune. Qui peut utiliser un outil ? Qui peut en définir un nouveau ? Quels droits conserve le compte de service quand la demande quitte la fenêtre de conversation ?

Pour contrôler le résultat, relisez le brouillon depuis le compte de l’éditeur et examinez la page depuis celui du visiteur. Les deux séries donnent de bonnes raisons de poursuivre l’observation après un premier succès.

- Dans les [essais Open WebUI](Open-WebUI/Playwright-OWUI/README.md), le scénario censé vérifier la séparation de deux établissements exige deux catalogues de modèles non vides. Le résultat de l’accès entre les espaces figure au journal sans déterminer le verdict.
- Dans les [essais WordPress](AI-Engine-WordPress/05-Playwright-AI-Engine/README.md), un réglage activé par l’API est bien relu comme actif. À l’ouverture de la page des réglages, le navigateur envoie deux mises à jour qui se chevauchent. À la relecture suivante, l’option est désactivée.

Dans votre compte rendu, écrivez qui a observé quoi et à quel moment. Pour l’auteur du manuscrit, la phrase décisive pourrait être « Depuis la page publique, j’ai retrouvé la notice approuvée ». Quelle observation supplémentaire faudrait-il pour le rassurer sur le sort de l’avis du comité ?

### Reconnaître une voix

Revenons à *Style* et à *Expression*. Dans le [carnet de la médiathèque](differencier-les-assistants.ipynb), les deux rôles ont été délibérément écrits pour se ressembler. *Relecture* travaille aussi sur la phrase, avec une autre posture. L’expérience pose à chaque assistant les mêmes questions ouvertes. « Je veux écrire une scène dans un port de pêche en 1930. » Allez-vous chercher des archives, construire une scène ou écouter les mots ?

Le premier calcul compare les vocabulaires. L’indice de Jaccard divise le nombre de mots distincts communs par le nombre de mots distincts réunis, une fois les mots fréquents filtrés. *Style* et *Expression* arrivent en tête avec 0,26. À partir de quelle valeur faudrait-il réunir deux entrées du menu ? Le classement seul ne le dit guère.

Le second calcul change la question. Il représente les réponses par des vecteurs de mots pondérés selon leur fréquence dans le texte et dans le corpus, méthode dite TF-IDF. Le vocabulaire et les poids sont calculés sur l’ensemble de la collecte. Pour attribuer une réponse, le programme l’écarte du calcul des profils moyens, puis cherche le profil le plus proche. Sur les sorties conservées, la méthode retrouve l’auteur dans **17 cas sur 36**, soit 0,47 contre 0,17 en choisissant uniformément au hasard.

Lisez la matrice ligne par ligne. Pour ce modèle et les six questions retenues, chaque réponse de *Style* est attribuée à *Expression*, et réciproquement. *Relecture* n’est jamais reconnu non plus, mais ses réponses se répartissent entre quatre autres profils. La première erreur suggère de rapprocher deux rôles. La seconde invite à chercher ce que les questions laissent réellement exprimer à la personne chargée de relire.

Pour décider de conserver un assistant, revenez aussi au texte de l’auteur. Quelle suggestion lui a permis de reprendre son chapitre ? On peut reconnaître une voix avec certitude et rester tout aussi bloqué qu’avant.

## Installation et prérequis

Les visites, les schémas, le comparatif et les résultats du carnet se lisent sans compte. Pour refaire une expérience, choisissez son environnement.

- **Atelier d’écriture.** Prévoyez Jupyter, Python 3.10 ou plus récent, `numpy` et `openai`. Avant de lancer la collecte, définissez `COURSIA_LLM_BASE_URL`, `COURSIA_LLM_API_KEY` et `COURSIA_LLM_MODEL` pour un service de conversation autorisé et compatible. Vérifiez la destination et la prise en charge des paramètres du moteur. Le carnet affiche des extraits et des tableaux. Pour recalculer tous les profils, il faut disposer des réponses complètes.
- **Open WebUI.** Les [prérequis du parcours](Open-WebUI/README.md#installation-et-prérequis) distinguent les exercices Python, l’inventaire des tests avec Node.js et les essais avec Chromium sur des instances de formation.
- **WordPress.** Préparez [le site jetable](AI-Engine-WordPress/instance-jetable/README.md) avec Docker Compose. Les [prérequis par atelier](AI-Engine-WordPress/README.md#installation-et-prérequis) indiquent quand un moteur de langage est nécessaire. Certains essais écrivent des pages et modifient la configuration.

Utilisez des textes fictifs. Gardez les paramètres de connexion, les fichiers de session et les traces du navigateur hors du dépôt. Examinez les résultats et les captures avant de les partager.

## Pour aller plus loin — Recherche

### Quand la question laisse une trace

Imaginez deux assistants qui donnent exactement les mêmes réponses. À la première question, chacun écrit « phare ». Aux suivantes, tous deux écrivent successivement « voile », « écume », « rocher », « marée » et « filet ». Que va prédire le classement du carnet pour le premier « phare » ?

Retirez cette réponse du profil de son auteur. Chez lui, il ne reste aucune occurrence de « phare ». Chez le voisin, il en reste une. Le calcul attribue donc la réponse au voisin. Il se trompe ainsi à chaque essai, dans les deux sens.

Retirez maintenant la question entière, donc les deux occurrences de « phare ». Les profils deviennent identiques et les deux scores de proximité valent zéro. La fonction du carnet utilise `argmax` et attribuerait la réponse au premier nom dans l’ordre alphabétique. Notez l’égalité avant cette attribution. Voilà deux résultats très différents pour les mêmes assistants. Ce petit exemple explique comment l’échange systématique des étiquettes peut se produire. Il reste à mesurer la part de cet effet dans les textes de Valmont.

Essayez les deux méthodes sur une nouvelle collecte. Pour la seconde, écartez de tous les profils les réponses à la question évaluée, ajustez le vocabulaire et les poids sur les seules questions restantes et relevez les égalités. Signalez séparément les réponses dont aucun mot ne figure dans le vocabulaire ainsi obtenu. Comparez les résultats par question avant et après la réécriture d’une consigne. Si vous remplacez les mots par des représentations sémantiques, gardez les mêmes découpages. À quelle condition conseilleriez-vous désormais à l’auteur de changer d’assistant ?

## Ressources — Tous niveaux

- [Quand la vérification est verte et le système est cassé](../../../docs/reference/verification-verte-systeme-casse.md) et [méthode de contrôle des pages et des captures](AI-Engine-WordPress/06-Securite-et-Methode/README.md) pour concevoir un essai à partir de l’expérience du lecteur.
- [Spécification de MCP](https://modelcontextprotocol.io) pour suivre les échanges entre un client et les services qui proposent les outils.
- [IA générative](../README.md) et [catalogue du cours](../../../COURSE_CATALOG.generated.md) pour poursuivre au-delà des plateformes.
