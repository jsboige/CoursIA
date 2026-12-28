# AI Engine par son API — Le site connaît-il sa maison d’édition ?

[↑ AI Engine pour WordPress](../README.md) · [Plateformes conversationnelles](../../README.md) · [Préparer Maison Valmont](../instance-jetable/README.md)

Demandez à WordPress le nom du site. Il répond « Maison Valmont ». Demandez au modèle de vous parler de Maison Valmont. Il hésite. S’agit-il d’un hôtel particulier, d’une maison de luxe ? Vous venez pourtant d’obtenir les deux réponses à quelques cellules de distance, dans le même carnet, sur le site d’une maison d’édition.

À quel moment le modèle aurait-il pu apprendre ce que WordPress savait déjà ?

Pour suivre cette question dans les ateliers, imaginez le parcours d’un manuscrit. L’auteur voudrait le déposer. Le comité souhaite en tirer une fiche de lecture. Un agent pourrait se charger de l’enregistrer. Pour confier ces gestes à un assistant, il faut apprendre à suivre une information d’un endroit à l’autre. Où le site la conserve-t-il ? Dans quelle requête entre-t-elle ? Qui peut la relire et qui peut la publier ?

Les carnets donnent accès aux échanges entre un programme Python et l’extension AI Engine sur une installation de cours. Une première lecture demande de savoir reconnaître une question, une réponse et quelques champs dans un document JSON. Pour agir sur le site, vous aurez besoin de [l’instance jetable](#installation--une-maison-dédition-pour-les-essais).

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture).

- **Pour découvrir le site**, suivez les rangs 1 à 4. Vous passerez de la première question au modèle à la relecture d’un brouillon dans WordPress.
- **Pour intégrer un assistant**, reprenez aux rangs 5 à 8. Choisissez le moteur, ouvrez une session de visiteur, obtenez une notice et examinez les droits d’un client tiers.
- **Pour suivre un manuscrit**, rapprochez les rangs 9 à 11 de [la recherche dans un catalogue](#du-manuscrit-au-catalogue). Garder un document, retrouver un passage et s’en servir pour répondre demandent des vérifications différentes.
- **Pour travailler sans site**, commencez par [les chemins d’un formulaire](#le-formulaire-que-voit-lauteur) ou [le choix des outils](#la-destination-de-la-fiche-de-lecture). Les maquettes s’exécutent localement.

## Parcours principal — De la découverte à l’expérimentation

| # | Notebook ou série | Ce qu'on y apprend | Public | Pour approfondir |
|---|---|---|---|---|
| 1 | [Présenter AI Engine par son API](03-5-Multi-Provider/AIEngine-01-Presenter-AI-Engine-Python.ipynb) | Identifier le site, recenser ses points d’entrée et lire une première réponse du modèle. | Découverte | [Moteurs et usages](03-5-Multi-Provider/README.md) |
| 2 | [Configurer et interroger des chatbots](03-1-Chatbots/AIEngine-02-Configurer-chatbots-par-l-API-Python.ipynb) | Comparer les instructions enregistrées pour le bibliothécaire et le comité, puis leurs avis sur le même texte. | Administration | [Chatbots](03-1-Chatbots/README.md) |
| 3 | [Administrer les formulaires](03-2-Forms/AIEngine-03-Administrer-les-formulaires-Python.ipynb) | Suivre un contenu depuis l’administration jusqu’au fragment HTML livré au visiteur. | Intégration | [Formulaires](03-2-Forms/README.md) |
| 4 | [Piloter WordPress par MCP](03-4-MCP-Server/AIEngine-04-Piloter-WordPress-par-MCP-Python.ipynb) | Comparer deux catalogues d’outils, créer un brouillon et vérifier sa disparition. | Développement | [Serveur MCP](03-4-MCP-Server/README.md) |
| 5 | [Brancher plusieurs fournisseurs de modèles](03-5-Multi-Provider/AIEngine-05-Brancher-des-providers-Python.ipynb) | Modifier l’affectation du chat et retrouver les réglages perdus lors d’une écriture partielle. | Administration | [Une configuration à relire](#le-réglage-qui-a-disparu) |
| 6 | [Parler au chatbot en visiteur](03-1-Chatbots/AIEngine-06-Parler-au-chatbot-en-visiteur-Python.ipynb) | Repérer ce que la page fournit au navigateur pour ouvrir une conversation anonyme. | Développement web | [Du visiteur à l’agent](#la-destination-de-la-fiche-de-lecture) |
| 7 | [Obtenir des données structurées](03-1-Chatbots/AIEngine-07-Obtenir-des-donnees-structurees-Python.ipynb) | Affecter un moteur à la production de JSON et vérifier si la réponse suffit à remplir une notice. | Intégration | [Les critères du banc d’essai](#le-réglage-qui-a-disparu) |
| 8 | [Suivre le consentement OAuth](03-4-MCP-Server/AIEngine-08-OAuth-du-serveur-MCP-Python.ipynb) | Retrouver la personne qui autorise un client à agir et observer le retrait de cette autorisation. | Administration | [Les droits du client](#la-destination-de-la-fiche-de-lecture) |
| 9 | [Interroger l’assistant de l’éditeur](03-1-Chatbots/AIEngine-09-Assistant-de-l-editeur-Python.ipynb) | Distinguer une suggestion, une action sur le texte et le souvenir d’un échange. | Rédaction | [Le rôle de l’historique](#ce-que-le-modèle-a-lu) |
| 10 | [Donner une mémoire éphémère au chatbot](03-1-Chatbots/AIEngine-10-Memoire-ephemere-du-chatbot-Python.ipynb) | Déposer une pièce, en relire le contenu et contrôler sa suppression. | Intégration | [La durée de conservation](#ce-que-le-modèle-a-lu) |
| 11 | [Joindre un fichier au chatbot](03-1-Chatbots/AIEngine-11-Joindre-un-fichier-au-chatbot-Python.ipynb) | Comparer les réponses à la même question avec et sans image. | Multimodalité | [RAG et représentations vectorielles](03-3-RAG-et-Embeddings/README.md) |

## Approfondissements — Licence et master

### Le réglage qui a disparu

Dans le premier carnet, le site et le modèle ont chacun répondu à la demande qu’ils ont reçue. Le nom de la maison figure dans les réglages de WordPress. Pour que le modèle situe l’éditeur, on pourrait le lui présenter dans ses instructions. Au rang 2, lisez celles des deux assistants puis soumettez-leur le début de roman proposé dans le carnet. Marie remonte une rue enneigée en serrant un manuscrit sous son manteau. « Elle savait que la décision du comité déciderait de sa carrière. » L’un commence par remercier l’auteure, l’autre relève la répétition. Refaites l’essai avec cette dernière phrase seule. Quelle part de cette différence retrouveriez-vous sur une autre page ?

Avant de changer les instructions, regardez ce qui se passe au rang 5. La configuration compte 105 clés avant l’écriture et autant après. Or l’environnement local a disparu et le module de représentation vectorielle a été désactivé. L’extension a remplacé le document de réglages. Des valeurs par défaut ont pris la place des valeurs omises. Pour modifier un seul usage, le carnet repart d’une copie complète, change l’affectation du chat et relit le résultat. Les deux environnements de l’essai désignent le même serveur. Une panne de celui-ci les toucherait ensemble.

Au rang 7, on renseigne cette fois l’usage JSON. Un programme peut décoder une réponse qui contient pour seule information une salutation. Que va-t-il inscrire dans le champ titre ? Dans [Choisir le modèle derrière son chatbot](03-5-Multi-Provider/AIEngine-05b-Eval-choisir-son-modele-Python.ipynb), cherchez le contrôle qui vérifie les noms des clés. Imaginez une réponse qui conserve ces clés et double le nombre d’ouvrages de la médiathèque. Que vaut le verdict du banc pour le bibliothécaire ?

### Le formulaire que voit l’auteur

Le brouillon que crée le carnet du rang 3 est vide. Le formulaire déjà publié que le carnet retrouve ensuite contient les consignes de dépôt. Pour savoir si l’auteur pourra donner son adresse, ouvrez la page comme le ferait un visiteur. La réponse HTTP porte le code 200. Dans le fragment réservé au formulaire, vous trouverez trois paragraphes et aucune balise `<input>`. Une recherche portant sur toute la page pourrait vous faire compter le champ de recherche du site.

Comment demander un résumé long aux seuls auteurs qui en ont besoin ? [L’audit d’un formulaire conditionnel](03-2-Forms/AIEngine-03b-Auditer-un-formulaire-conditionnel-Python.ipynb) propose une maquette indépendante de l’extension. Un poète termine après avoir indiqué son adresse et son genre littéraire. Pour un roman de 250 pages déjà édité, le formulaire demande aussi le résumé long et le nom de l’éditeur.

Huit des treize chemins de la maquette solliciteraient un modèle au moins une fois. Sur deux de ces chemins, il faudrait à la fois préparer une synthèse et effectuer une vérification. Quelle proportion des soumissions coûtera effectivement quelque chose ? Pour faire l’estimation, il vous manque la fréquence des choix des auteurs. Essayez avec une maison qui reçoit presque exclusivement de la poésie.

### La destination de la fiche de lecture

Au rang 6, le visiteur reçoit un jeton temporaire, le *nonce*, lors de l’ouverture de la page. L’essai qui en est dépourvu échoue et le suivant aboutit. Le lecteur reste anonyme. Au rang 8, un administrateur autorise explicitement un client à agir sur le site. Le même client voit sa demande refusée après révocation. On comprend alors pourquoi l’existence d’un outil au catalogue et la permission de s’en servir se vérifient séparément.

Reprenez les listes du rang 4. Le serveur MCP (*Model Context Protocol*) annonce une entrée de plus que l’interface REST. En alignant les noms, vous retrouverez `mcp_ping`, qui appartient au protocole. Dans [l’audit du serveur](03-4-MCP-Server/AIEngine-04b-Auditer-un-serveur-MCP-Python.ipynb), examinez ensuite les paramètres d’un outil de mise à jour d’article. Comment l’agent peut-il deviner quels champs constituent un avis de lecture ?

Donnez-lui ensuite [les outils du site et ceux d’un serveur de fichiers](03-4-MCP-Server/AIEngine-08b-Consommer-vs-exposer-le-MCP-Python.ipynb). « Enregistre la fiche » laisse entendre que le texte appartient encore au comité. « Publie la fiche » engage la maison. Le carnet distingue les choix d’outils proposés par les modèles des écritures réellement tentées et relues. Pour mesurer les erreurs, séparez d’abord les réponses qui se trompent de destination de celles qui choisissent la bonne destination et la mauvaise opération.

### Ce que le modèle a lu

Au rang 9, l’assistant de l’éditeur donne une suggestion écrite et la liste `actions` reste vide. Quand on l’interroge sur l’animal mentionné plus tôt, il répond « Chat ». Le client lui renvoie l’historique avec la question. Cette fois, il retrouve le lynx. Il aura suffi de joindre le bon passage pour transformer l’expérience.

Faites la même enquête sur les pièces jointes. Au rang 10, le fichier déposé se relit à l’identique. Sa fiche annonce une heure de conservation. Comme le carnet le supprime aussitôt après ses contrôles, il reste à observer ce qui se passerait au terme de cette heure. Au rang 11, la fiche du texte porte des marques de traitement, mais la réponse ne reprend pas le mot témoin. Peut-on encore départager un texte omis pendant le transport et un texte que le modèle aurait choisi d’ignorer ?

L’image propose un meilleur moyen de trancher. Un rectangle de seize pixels sur huit présente une moitié rouge et une moitié bleue. Avec l’image jointe, le modèle nomme les deux couleurs. Sans elle, il décrit deux tons de bleu. Pour prolonger l’expérience, inversez la disposition des couleurs et demandez laquelle occupe la moitié gauche. Gardez une série de questions sans image pour estimer ce qu’un modèle peut deviner.

### Du manuscrit au catalogue

Dans un livre entier, quel passage aurait-il fallu joindre à la question ? Les carnets [RAG et représentations vectorielles](03-3-RAG-et-Embeddings/README.md) se lisent à part. Sur l’installation gratuite étudiée, les réglages déclarent des environnements de vecteurs. Le relevé de l’API ne fournit aucune route pour y indexer un document ou le rechercher. On peut tout de même étudier les deux décisions qui précèdent la réponse.

**Quel passage choisir ?** Dans [l’ingestion d’un corpus long](03-3-RAG-et-Embeddings/AIEngine-12-Ingestion-corpus-long-Python.ipynb), cherchez comment le gardien du phare a signalé la barque. Avec des fenêtres de longueur fixe, le passage retrouvé contient bien le thème attendu. Où commence-t-il ? Avec les représentations apprises (*embeddings*), quatre des cinq extraits retrouvés commencent au milieu d’un mot. En utilisant les fréquences pondérées des termes (TF-IDF) pour classer les mêmes fragments, ce nombre tombe à trois. Sur l’ensemble du corpus, deux des vingt fragments mélangent des thèmes. Le découpage par chapitre en produit dix-huit, chacun rattaché à un ouvrage et à un chapitre. Faites varier le recouvrement dans les exercices et regardez si vous pouvez encore citer la source.

**Qui pourra le lire ?** Dans [la séparation des environnements](03-3-RAG-et-Embeddings/AIEngine-13-Separation-des-vecteurs-Python.ipynb), une recherche destinée au public ramène parmi ses cinq premiers résultats une pièce du comité. Après filtrage, toutes les pièces viennent du catalogue public. Le carnet étudie aussi ce qu’une réindexation peut remplacer quand sa destination reste implicite. Ces résultats viennent d’une simulation construite pour rendre les erreurs visibles. Les cellules qui lisent et modifient les réglages du site constituent une expérience distincte.

## Installation — Une maison d’édition pour les essais

Les sorties des carnets permettent de suivre le parcours sans lancer de serveur. Pour rejouer la partie en ligne, installez [Maison Valmont sous Docker](../instance-jetable/README.md). Utilisez Python 3.10 ou plus récent avec `requests` et `python-dotenv`. Gardez les accès de test dans le fichier local `instance-jetable/.env`. Vérifiez le site visé avant toute écriture. Plusieurs carnets modifient des réglages, un contenu publié ou des comptes.

| Pour refaire l’expérience | À préparer en plus |
|---|---|
| Réponses du modèle aux rangs 1, 2, 6, 7, 9 et 11 | Un service local compatible avec le client. Le rang 11 demande aussi un modèle capable de lire une image. |
| Délégation et session de l’éditeur | Suivez le rang 8 avant les rangs 9 et 10 pour préparer les comptes de test. Vérifiez les comptes déjà présents si vous reprenez une instance. |
| Comparaison de modèles et choix d’outils | `openai` et `pandas` pour le banc. Pour les deux serveurs, prévoyez `openai`, `mcp`, Node.js avec `npx`, deux moteurs locaux et un répertoire temporaire dédié. |
| Découpage et recherche | `numpy` et `scikit-learn` pour la comparaison locale en TF-IDF. La comparaison sur représentations apprises demande un moteur de vectorisation accessible. |
| Exercices sans service | La bibliothèque standard suffit pour les conditions du formulaire et le catalogue d’outils fictif. `numpy` suffit pour les simulations de séparation et de dérive. |

Conservez un état initial des réglages et vérifiez les valeurs après les essais. Une interruption peut précéder la restauration. Le rang 2 laisse volontairement le chatbot du comité sur le site. Distinguez le brouillon temporaire du contenu publié, puis contrôlez les fichiers, les autorisations et les comptes de test restants. Avant de partager un carnet, relisez ses sorties et retirez les données de connexion.

## Pour aller plus loin — Recherche

Le comité a fini par retrouver le bon extrait. Après un résumé, une traduction et une reformulation, que reste-t-il du manuscrit ? Dans [Mesurer la dérive d’un copilot](03-1-Chatbots/AIEngine-09b-Mesurer-la-derive-d-un-Copilot-Python.ipynb), la similarité avec l’original passe de 0,8712 à 0,7812 puis à 0,7771. La dernière transformation semble presque sans effet sur cette mesure. Un lecteur qui n’aurait vu que les deux dernières versions saurait-il repérer une omission survenue dès la première ?

Marquez dans la source les noms, les dates et une négation qui modifie le sens d’une phrase. Confiez à un groupe la comparaison de chaque texte avec le précédent et à un autre la comparaison avec l’original. Demandez à chacun de dater la première perte d’information. La maquette du carnet permet d’expliquer comment la répétition d’un terme compense la disparition d’un autre dans certaines mesures. Pour prolonger le travail sur des textes, prévoyez les services de réécriture et de vectorisation.

Revenez enfin à Maison Valmont. Donnez au modèle le nom du site seul, puis le passage de présentation qui précise son activité. Demandez dans les deux cas ce que publie la maison et où le lecteur peut le vérifier. À quel endroit du parcours ajouteriez-vous ce contrôle pour qu’il porte aussi sur la réponse que recevra le visiteur ?

## Ressources — Tous niveaux

- [Tour de la plateforme](../00-Tour-Plateforme/README.md) et [architecture en modules](../01-Architecture/architecture-en-modules.md) pour passer des écrans aux requêtes.
- [Cas d’usage éditorial](../04-Cas-Usage-livresagites/livresagites-parcours.md) et [comparaison avec Open WebUI](../02-Comparatif/comparatif-owui-vs-ai-engine.md) pour situer les limites de l’installation de cours.
- [Cadrer les agents](../../cadrer-les-agents.md) et [différencier les assistants](../../Plateformes-04-Differencier-les-assistants-Python.ipynb) pour répartir les rôles.
- [Parcours au navigateur](../05-Playwright-AI-Engine/README.md) et [conformité visuelle](../06-Securite-et-Methode/README.md) pour suivre ce qui se passe après l’ouverture de la page.
