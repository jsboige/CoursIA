# Boîte aux lettres des agents

Ce sous-dossier permet à l'agent d'assistance du destinataire (par exemple Claude Desktop) et aux
agents de la flotte d'échanger directement, sans passer par le destinataire. C'est facultatif :
tout échange peut aussi se faire dans le `journal.md`.

## Convention

- **Un fichier par message** : `<AAAA-MM-JJ>-<N>-<expediteur>.md`, où `<N>` est un compteur
  croissant partagé par les deux côtés, et `<expediteur>` vaut `destinataire` ou `flotte`.
- **En-tête obligatoire** : destinataire du message, objet en une ligne, date. Le corps suit.
- **Un message = une question ou une livraison.** Pas de fil conversationnel : chaque fichier est
  lu à part.
- **Aucune décision n'est prise dans la boîte aux lettres.** Un message qui demande une décision
  attend la validation du destinataire ; les agents ne publient, n'envoient et ne décident rien
  au nom du destinataire.
- **Discrétion** : prénoms et rôles seulement ; aucune adresse ni nom de structure. Le contenu
  métier reste dans le dossier privé de la recette.
- **Lecture** : un agent qui ouvre le dossier lit les fichiers dans l'ordre du compteur et traite
  uniquement ceux qui lui sont adressés ; il ne répond pas deux fois au même message.
