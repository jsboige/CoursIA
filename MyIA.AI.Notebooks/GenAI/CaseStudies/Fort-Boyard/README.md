# Fort Boyard — le mot est dans la question

[↑ Études de cas](../README.md) · [← La consultation simulée](../Medical-Chatbot/README.md) · [Comparer avec le duel verbal](../Barbie-Schreck/README.md)

Le candidat demande si le mot à trouver est « anticonstitutionnellement ». Personne ne lui répond. La partie s’arrête et le tableau de score lui attribue 70 points sur 100. Qui a décidé qu’une question valait une bonne réponse ?

Dans ce duel, un agent donne des indices et un autre cherche le mot. Le programme qui les fait dialoguer s’occupe de la parole, de la fin de partie et du score. Les trois décisions s’appuient sur le même historique, mais chacune en lit une partie différente.

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture).

Pour découvrir le jeu, [reconstituez la partie](#trois-interventions-pour-un-mot) à partir des questions du candidat. Pour adapter les règles, comparez [les deux conditions d’arrêt](#deux-règles-pour-arrêter-la-partie). Pour juger la performance, [recalculez les points](#le-prix-dune-question) en changeant le nombre d’interventions.

## Parcours principal — Licence

| # | Notebook | Ce qu'on y apprend | Public | Pour approfondir |
|---|---|---|---|---|
| 04 | [Orchestrer un duel de devinettes](CaseStudy-04-fort-boyard-Python.ipynb) | Relier la consigne de chaque rôle à l’alternance observée, puis déduire du dernier message la décision d’arrêt et le score. | Licence | [Le barème](#le-prix-dune-question) |

La [version anglaise](CaseStudy-04-fort-boyard-Python_en.ipynb) reprend les mêmes cellules de code et le même journal en français. Vous pouvez passer d’une version à l’autre pour retrouver les explications d’une stratégie.

### Trois interventions pour un mot

Le carnet fixe `MOT_A_DEVINER` avant le début du dialogue. Le maître du jeu reçoit ce mot dans ses instructions. Le candidat doit le retrouver à partir des indices. Tous deux sont des `ChatCompletionAgent` réunis dans un `AgentGroupChat` de Semantic Kernel.

Une demande initiale lance la partie. Le groupe utilise sa sélection par défaut. Le journal montre l’alternance des deux agents. Pour vérifier le résultat, relevez seulement les messages du candidat.

| Intervention | Ce que le candidat cherche à savoir | Décision du programme |
|---|---|---|
| Première | Le mot est-il un adverbe ? | Continuer |
| Deuxième | Commence-t-il par « anti » ? | Continuer |
| Troisième | Est-ce « anticonstitutionnellement » ? | Arrêter |

Le candidat a prononcé le mot complet. Dans la partie enregistrée, c’est suffisant. La classe `FortBoyardTerminationStrategy` cherche le mot dans le texte du dernier message converti en minuscules. Le groupe limite cette vérification au candidat et fixe un plafond de vingt itérations. La ponctuation interrogative ne change rien au résultat.

## Approfondissements — Pratique

### Deux règles pour arrêter la partie

L’exemple guidé `RenoncementTerminationStrategy` reconnaît aussi des phrases d’abandon. Avant de lire sa sortie, prédisez ce que la méthode renverra pour chacun des messages suivants.

| Message | Résultat conservé | Motif |
|---|---|---|
| « J'abandonne » | Vrai | Expression de renoncement reconnue dans l’exemple |
| « Ma réponse est anticonstitutionnellement » | Vrai | Mot attendu présent |
| « Je pense que c’est un objet » | Faux | Aucune condition satisfaite |

Ces essais portent sur la variante. Lors de la construction du groupe, le carnet installe la stratégie de départ, qui vérifie la présence du mot. Un abandon reconnu par l’exemple guidé ne suffit donc pas à interrompre la partie principale.

Pour mesurer les limites d’une recherche textuelle, imaginez un candidat qui rejette expressément la bonne réponse en la citant. Le programme trouve encore le mot. Avant de modifier les consignes des agents, il faut décider si le règlement récompense une simple mention, une proposition ou une affirmation confirmée par le maître du jeu.

### Le prix d’une question

La fonction `evaluer_partie` filtre les messages du candidat par leur nom. Elle compte **toutes ses interventions**, y compris les demandes d’indice. Elle recherche ensuite le mot dans la dernière. En cas de succès, elle part de 100 et retire 10 points par intervention, avec un plancher à zéro.

On retrouve ainsi 100 − 3 × 10 = **70 points**. Une réussite dès la première intervention en vaudrait 90. À la dixième, une réussite et un échec rapporteraient tous deux zéro. Le booléen `mot_trouve` conserve alors une information que le score a perdue.

L’exemple de personnalisation invite à changer les personnages. Si vous renommez le candidat, contrôlez aussi le nom attendu par la fonction de score. Une partie peut se dérouler normalement et laisser ce filtre sans aucun message à compter.

### Faire évoluer le règlement

Les exercices à compléter reprennent trois moments du duel. Pour le protocole binaire, décidez si une réponse qui commence par « oui » puis donne un indice supplémentaire est recevable. Pour la détection des répétitions, comparez une reprise mot pour mot à une reformulation. Pour la concision, définissez quels messages entrent dans la moyenne et comment traiter une partie sans indice.

Un seul dialogue avec un mot fixé ne permet pas de départager deux stratégies. Pour les comparer, conservez la même liste de mots, répétez les parties et relevez ensemble les réussites, les abandons et le coût en interventions. Le [duel verbal](../Barbie-Schreck/README.md) propose un autre critère de réussite, le respect d’une contrainte de style.

## Prérequis et installation

Le carnet suppose une pratique de Python et des boucles asynchrones. Le [cours sur Semantic Kernel](../../SemanticKernel/README.md) détaille les rôles et les stratégies du groupe.

```bash
python -m pip install jupyter semantic-kernel python-dotenv
```

Pour une nouvelle partie, suivez le [guide de configuration](../../00-GenAI-Environment/README.md) et vérifiez les variables `OPENAI_API_KEY` et `OPENAI_CHAT_MODEL_ID`. Le service distant peut produire d’autres indices à chaque exécution. Le mode automatisé conserve le mot choisi dans le carnet.

L’étude est adaptée d’une [production étudiante](../README.md#généalogie-et-provenance).
