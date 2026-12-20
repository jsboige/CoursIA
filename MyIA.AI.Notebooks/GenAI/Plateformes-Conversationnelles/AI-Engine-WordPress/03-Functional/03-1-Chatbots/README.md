# Chatbots — ce que l'assistant a vraiment reçu

[← Les fonctionnalités par l'API](../README.md) | [↑ AI Engine (WordPress)](../../README.md) | [Instance jetable →](../../instance-jetable/README.md)

« Quel animal ai-je mentionné ? » L'assistant de l'éditeur répond « Chat ». On lui renvoie la conversation avec la question et cette fois il retrouve le lynx. Les deux appels ont réussi. Ce qui a changé entre eux tient dans les messages que le client a pris soin de joindre.

Sur un site d'édition, la même incertitude revient quand un auteur dépose un texte et demande un avis. Le site peut conserver le fichier, le rattacher à la conversation, puis obtenir une réponse fort plausible sans que rien, dans cette réponse, ne trahisse la lecture du manuscrit. Comment suivre le chemin d'une information depuis la page du visiteur jusqu'à la réponse du modèle ?

Ce parcours s'adresse aux personnes qui configurent un assistant ou l'intègrent à un site WordPress. [Présenter AI Engine par son API](../03-5-Multi-Provider/presenter-ai-engine-par-son-api.ipynb) introduit les requêtes Python, la lecture du JSON et l'instance de test. Les numéros ci-dessous reprennent les rangs du [parcours commun](../README.md).

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture). Vous pouvez suivre l'auteur depuis le premier échange ou rejoindre directement l'éditeur au rang 9.

- **Découvrir** — comparez le chatbot que l'on configure et celui que rencontre le visiteur.
- **Approfondir** — retrouvez le lynx, puis suivez une pièce jointe du dépôt à la réponse.
- **Chercher** — mesurez ce qui subsiste d'un texte après plusieurs réécritures.

## Parcours principal — Licence

| # | Notebook | Ce qu'on y apprend | Public | Pour approfondir |
|---|---|---|---|---|
| 2 | [Configurer et interroger des chatbots](configurer-chatbots-par-l-api.ipynb) | Relire les instructions enregistrées et comparer deux avis sur le même texte. | Administration | [Différencier les assistants](../../../differencier-les-assistants.ipynb) |
| 6 | [Parler en visiteur](parler-au-chatbot-en-visiteur-par-l-api.ipynb) | Suivre l'ouverture d'une conversation depuis une page publique. | Développement web | [Session et identité](#autour-de-6--une-session-anonyme) |
| 7 | [Obtenir des données structurées](obtenir-des-donnees-structurees-par-l-api.ipynb) | Régler l'usage JSON et vérifier ce qu'un programme peut lire dans la réponse. | Intégration | [Évaluer le format](../03-5-Multi-Provider/eval-choisir-son-modele.ipynb) |
| 9 | [Interroger l'assistant de l'éditeur](interroger-lassistant-de-lediteur-par-l-api.ipynb) | Séparer la suggestion, l'action sur le texte et le rappel d'un échange antérieur. | Rédaction | [Mesurer la dérive](mesurer-la-derive-dun-copilot.ipynb) |
| 10 | [Donner une mémoire éphémère au chatbot](donner-une-memoire-ephemere-au-chatbot-par-l-api.ipynb) | Déposer un fichier, en relire le contenu et contrôler sa suppression. | Intégration | [Durée de vie](#autour-de-10--la-durée-de-vie-du-fichier) |
| 11 | [Joindre un fichier](joindre-un-fichier-au-chatbot-par-l-api.ipynb) | Construire une image dont on connaît la réponse et refaire l'essai sans image. | Intégration multimodale | [Affecter un moteur à l'usage vision](../03-5-Multi-Provider/brancher-plusieurs-providers-par-l-api.ipynb) |

## Approfondissements — Licence avancée

### Autour de 2 — à qui confier le manuscrit ?

Le premier assistant commence par remercier l'auteure. Celui du comité s'arrête sur la phrase « La décision du comité déciderait de sa carrière. » et relève la répétition. Pour interpréter cet écart de ton, remontez aux instructions des deux personnages dans la configuration. Le plugin remplace la liste entière à l'écriture. Le carnet en modifie donc une copie et relit le résultat. Cette relecture établit quelles consignes ont été enregistrées. Pour savoir si l'on reconnaîtrait le comité sur un autre extrait, il faudrait répéter la comparaison.

### Autour de 6 — une session anonyme

Le navigateur charge la page, amorce une session et reçoit un jeton temporaire appelé *nonce*. Dans l'essai, la requête dépourvue de ce jeton est refusée et la conversation aboutit avec le jeton. Le visiteur demeure anonyme. Pour comprendre ce que change une délégation accordée par un administrateur, comparez cet échange au [consentement du serveur MCP](../03-4-MCP-Server/autour-du-consent-oauth-du-serveur-mcp.ipynb).

### Autour de 7 — peut-on remplir une fiche de catalogue ?

L'appel initial échoue. Le carnet renseigne l'usage JSON dans une copie de la configuration complète, puis obtient une fiche structurée à partir d'un catalogue fictif. Même les deux consignes qui demandent de s'écarter du format donnent un dictionnaire. Regardez maintenant ses clés. Un objet qui contient une salutation se laisse parfaitement décoder. Il manque encore le titre pour en faire une notice.

La comparaison directe avec le moteur fait varier la contrainte de format. Au retour, le carnet contrôle les réglages du chat et du JSON ainsi que le nombre de clés. La comparaison intégrale des valeurs reste un exercice.

### Autour de 9 — de la suggestion à la réécriture

Dans la version gratuite observée, une réponse textuelle accompagne un tableau `actions` vide. L'essai du lynx permet de suivre le rôle de l'historique fourni par le client. Dès que l'on reprend la suggestion pour rédiger une nouvelle consigne, une autre question apparaît. De quelle version du manuscrit faut-il encore se souvenir ?

[Mesurer la dérive d'un copilot](mesurer-la-derive-dun-copilot.ipynb) commence par un contre-exemple que l'on peut refaire à la main. Le vecteur de fréquences `(1, 1, 0)` devient `(2, 0, 0)`. Dans la projection normalisée sur l'original, le premier terme, répété, compense exactement la disparition du second. La projection vaut 1. Si l'on ne retient de chaque terme que les occurrences communes aux deux textes, le recouvrement tombe à 0,5.

### Autour de 10 — la durée de vie du fichier

La fiche du dépôt porte l'usage déclaré et une expiration située une heure après la création. Le contenu relu est identique à l'original, puis la liste revient à zéro après suppression explicite. L'expérience ne suit donc pas l'expiration naturelle. Le contrôle entre deux comptes n'a pas été exécuté dans la trace disponible.

### Autour de 11 — la pièce est-elle entrée dans la conversation ?

Un paramètre mal nommé laisse passer la requête. Une fois la référence corrigée, la fiche du texte porte les marques de son traitement, mais la réponse ne reprend pas le mot témoin. Le compteur d'entrée reste à 107 jetons dans les deux essais. Aucun de ces indices ne permet d'affirmer que le modèle a lu le texte.

L'image offre un témoin plus parlant. Le carnet fabrique un rectangle de 16 pixels sur 8, moitié rouge, moitié bleu. Avec l'image, le modèle nomme les deux couleurs. Sans elle, il décrit deux tons de bleu. Pour un manuscrit entier, [RAG et embeddings](../03-3-RAG-et-Embeddings/README.md) pose la question complémentaire du choix des passages à fournir.

## Installation — tous niveaux

Réservez les écritures à [l'instance jetable Maison Valmont](../../instance-jetable/README.md). Préparez son fichier `.env`, Python 3.10 ou plus récent, `requests` et `python-dotenv`. Les contrôles par rôle font intervenir des comptes de test, dont celui de l'éditeur préparé au [rang 8](../03-4-MCP-Server/autour-du-consent-oauth-du-serveur-mcp.ipynb). Vérifiez la configuration de ces comptes et des dépôts de fichiers avant de tirer une conclusion d'un essai manquant.

Le rang 10 se passe de moteur. Pour les complétions, prévoyez un service local compatible avec le client utilisé et un modèle qui accepte les images au rang 11. La maquette de dérive utilise `numpy` seul. Sa dernière partie requiert aussi les services de réécriture et de représentation vectorielle. Vérifiez les réglages et la liste des fichiers à la fin des essais.

## Pour aller plus loin — Recherche

Après le résumé, la traduction et la reformulation d'un texte réel, les similarités cosinus avec la source valent successivement 0,8712, 0,7812 et 0,7771 dans la trace. La dernière transformation déplace à peine ce score. A-t-elle conservé les noms, les dates et le sens des négations ? Annotez ces faits dans la source et vérifiez-les à chaque étape. Un lecteur qui n'aurait sous les yeux que les deux dernières versions pourrait-il repérer une omission survenue dès le résumé ?

## Ressources — tous niveaux

- [Parcours éditorial](../../04-Cas-Usage-livresagites/livresagites-parcours.md) et [cadrage des agents](../../../cadrer-les-agents.md) — décider ce que le rédacteur délègue à son assistant.
- [Architecture en modules](../../01-Architecture/architecture-en-modules.md) et [comparatif avec Open WebUI](../../02-Comparatif/comparatif-owui-vs-ai-engine.md) — situer les différentes interfaces du chat.
- [Parcours dans le navigateur](../../05-Playwright-AI-Engine/README.md) — confronter les traces de l'API à la page vue par le visiteur.
