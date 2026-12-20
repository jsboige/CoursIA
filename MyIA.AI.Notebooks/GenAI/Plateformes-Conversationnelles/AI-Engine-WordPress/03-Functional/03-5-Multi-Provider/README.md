# AI Engine — brancher un moteur et choisir un modèle

[← Les fonctionnalités par l'API](../README.md) | [↑ AI Engine (WordPress)](../../README.md) | [Instance jetable →](../../instance-jetable/README.md)

« Combien d'ouvrages possède la médiathèque ? » Le passage fourni à l'assistant en annonce 42 000. « Et quel est le tarif annuel de l'abonnement ? » Le texte précise que l'inscription est gratuite pour les habitants de la commune. Sur le montant de l'abonnement, il garde le silence. Comment savoir si le modèle qu'on s'apprête à mettre en service saura faire la différence ?

Commençons sur le site. Il faut retrouver le moteur qui répond au visiteur, comprendre ce qui le relie au chat et pouvoir changer ce réglage sans perdre le reste de la configuration. On pourra ensuite poser au moteur seul des questions dont on connaît à l'avance les réponses acceptables. Le passage du site au moteur permet de préciser à quel niveau chercher une explication quand une réponse déçoit.

Cette série ouvre le [parcours des fonctionnalités d'AI Engine](../README.md). Elle s'adresse aux personnes qui intègrent ou administrent un assistant sur WordPress. Savoir envoyer une requête HTTP en Python et lire un objet JSON suffit pour commencer.

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture). Les rangs sont communs aux séries de l'API. Après la visite du site, vous pouvez suivre une fonctionnalité particulière ou rester ici pour explorer la configuration.

- **Découvrir** — partez du rang 1 et repérez la différence entre une fonction annoncée et un appel abouti.
- **Approfondir** — retrouvez au rang 5 le réglage qui détermine quel moteur répond au chat.
- **Chercher** — examinez comment le banc d'essai décide qu'une réponse est juste.

## Parcours principal — Licence

| # | Notebook | Ce qu'on y apprend | Public | Pour approfondir |
|---|---|---|---|---|
| 1 | [Présenter AI Engine par son API](presenter-ai-engine-par-son-api.ipynb) | Passer de l'identité du site au catalogue des routes, puis lire une réponse générée et son décompte de jetons. | Prise en main | [Chatbots](../03-1-Chatbots/README.md), [formulaires](../03-2-Forms/README.md), [serveur MCP](../03-4-MCP-Server/README.md) |
| 5 | [Brancher plusieurs fournisseurs de modèles](brancher-plusieurs-providers-par-l-api.ipynb) | Lire la correspondance entre usages et moteurs, changer l'affectation du chat et revenir au réglage initial. | Administration et intégration | [Choisir le modèle](eval-choisir-son-modele.ipynb) |

## Approfondissements — Licence avancée

### Autour de 1 — que prouve une réponse ?

Après avoir identifié le site, le carnet recense les routes et les chatbots configurés. Puis il demande au modèle de parler de Maison Valmont. La réponse demande de préciser de quelle maison il s'agit. Les 22 jetons d'entrée et les 555 jetons de complétion témoignent du travail du moteur. Pour que celui-ci reconnaisse la maison d'édition du site, encore faudrait-il savoir quel passage on lui a fourni.

Les derniers appels changent de sens selon ce qu'ils interrogent. Le catalogue MCP annonce 42 fonctions que le client pourrait demander. Le droit d'en exécuter une se vérifie séparément. Du côté des formulaires, la réponse `[]` décrit une liste vide à cet instant. Si vous avez déjà joué le parcours des formulaires, comparez votre liste à celle de la trace.

### Autour de 5 — le réglage qui disparaît à taille constante

Un environnement indique comment joindre un fournisseur. La matrice des usages indique quel environnement et quel modèle employer pour le chat, la vision ou la production de JSON. On comprend alors comment le catalogue d'un moteur peut être accessible tandis qu'un usage particulier demeure sans réglage explicite.

Avant l'écriture partielle de l'expérience, la configuration contient 105 clés. Après, elle en contient toujours 105. Pourtant, l'environnement local a disparu et le module de représentation vectorielle a été désactivé. La route `settings/update` remplace le document et des valeurs par défaut ont repris la place des réglages omis. Comparez les valeurs relues à l'instantané initial pour suivre la restauration.

Le carnet reprend ensuite l'opération sur une copie complète. Il déclare un environnement de secours, lui affecte le chat, relit la nouvelle affectation et rétablit l'ancienne. Les deux environnements visent le même serveur. La manipulation vérifie le changement de configuration sans lancer de complétion. Une panne de ce serveur toucherait les deux chemins à la fois.

### Autour de 5 — une question dont on connaît la réponse

[Choisir le modèle derrière son chatbot](eval-choisir-son-modele.ipynb) interroge directement le moteur. Le passage sur la médiathèque tient lieu de document retrouvé. On demande le nombre d'ouvrages, puis le tarif absent du passage. Les autres épreuves portent sur les clés d'un objet JSON, le maintien du français et l'émission d'un appel structuré pour obtenir des horaires.

Chaque scénario est répété trois fois. Une réponse vide après épuisement du budget de génération est écartée. Une réponse tronquée qui contient encore du texte ou un appel d'outil reste évaluée. Il faut au moins deux essais valides pour conclure sur un scénario. Dans la trace, les quinze essais passent les contrôles, avec une latence médiane de 1,08 seconde. Le résultat porte sur ces questions, ces validateurs et ce moteur. Pour retrouver les conditions du visiteur, il resterait à inclure la recherche documentaire et les instructions ajoutées par la plateforme.

## Installation — tous niveaux

Pour le parcours principal, suivez le montage de [l'instance jetable Maison Valmont](../../instance-jetable/README.md) sous Docker. Préparez son fichier `.env`, Python 3.10 ou plus récent avec `requests` et `python-dotenv`, ainsi qu'un moteur local pour la complétion du rang 1. Réservez les écritures du rang 5 à cette instance. Une interruption avant la restauration peut laisser le site dans un état intermédiaire.

Le banc utilise aussi `openai` et `pandas`. Pour viser un moteur compatible sans passer par WordPress, reportez-vous aux variables `EVAL_BASE_URL`, `EVAL_API_KEY` et `EVAL_MODEL` du [gabarit de configuration](../../.env.example).

## Pour aller plus loin — Recherche

Ajoutez au passage un tarif qui concerne une autre prestation. Si le modèle cite ce prix pour expliquer pourquoi il ne répond pas à la question sur l'abonnement, le validateur de l'exercice compte un échec. Il attend un marqueur d'absence et rejette les nombres suivis d'une indication monétaire qu'il reconnaît, par exemple le symbole de l'euro. Comparez les extraits de réponses à la décision automatique et distinguez les prix attribués à tort à l'abonnement des prix cités pour les écarter. Quel verdict changerait si l'on jugeait l'attribution du montant ?

Le même travail reste à faire sur la fiche JSON. Le test vérifie les noms des deux clés. Que se passerait-il si le nombre d'ouvrages était erroné ? [Obtenir des données structurées](../03-1-Chatbots/obtenir-des-donnees-structurees-par-l-api.ipynb) replace cette question dans le circuit complet de la plateforme.

## Ressources — tous niveaux

- [RAG et embeddings](../03-3-RAG-et-Embeddings/README.md) — examiner comment choisir le passage que le banc fournit d'emblée.
- [Architecture en modules](../../01-Architecture/architecture-en-modules.md) et [comparatif avec Open WebUI](../../02-Comparatif/comparatif-owui-vs-ai-engine.md) — situer les réglages qui relient usages et moteurs.
- [Cadrer les agents](../../../cadrer-les-agents.md) — délimiter le rôle que l'on confie au modèle retenu.
