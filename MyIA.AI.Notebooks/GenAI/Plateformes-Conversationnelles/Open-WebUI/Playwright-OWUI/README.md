# Playwright et Open WebUI — Peut-on ouvrir la nouvelle version aux classes ?

<!-- CATALOG-STATUS
series: GenAI-Open-WebUI
pedagogical_count: 0
breakdown: 
maturity: 
-->

[↑ Open WebUI](../README.md) · [Plateformes conversationnelles](../../README.md) · [Tour de l’interface](../00-Tour-Plateforme/README.md)

La première classe se connecte demain à huit heures. Le professeur doit pouvoir choisir le modèle du cours, les élèves interroger un document et chaque école retrouver son propre espace. Le rapport de la répétition générale vient d’arriver. La connexion fonctionne. Le chat a répondu au deuxième essai. Le test d’accès au panneau d’administration ne retrouve plus un bouton. Le scénario intitulé « isolation des données » est au vert.

Quel résultat allez-vous vérifier en premier ?

Ce rapport est fictif. Il tient dans une cellule du [carnet d’introduction](00-Parcours-QA-OWUI.ipynb). Vous pouvez ouvrir le fichier TypeScript qui contient le scénario d’isolation et lire ce qui le ferait échouer. Vous y trouverez une raison de vous intéresser de près à l’une des réussites.

Playwright permet de conduire le navigateur comme le ferait un utilisateur et d’interroger directement l’API du service. Dans Open WebUI, un clic peut lancer un calcul dont la durée et les mots de la réponse varient. Vous allez apprendre à choisir **le moment où regarder, la propriété à vérifier et la décision que le résultat permet de prendre**.

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture).

- **Pour découvrir**, [lisez le rapport](#le-rapport-de-la-veille) et choisissez une question à poser à la personne qui a mené les essais. Les sorties enregistrées suffisent.
- **Pour écrire un test**, partez du [sélecteur de modèles](#au-bon-endroit-au-bon-moment). Avec un peu de Python, vous pouvez travailler dans les carnets. Le scénario qui pilote le navigateur est en TypeScript.
- **Pour préparer une mise en service**, rapprochez [les résultats des deux écoles](#les-deux-écoles) et rédigez [un avis de déploiement](#la-décision-du-lendemain). Vérifiez ce que chaque établissement avait demandé.
- **Pour étudier les réponses variables**, comparez [une réponse commencée, une réponse complète et une réponse utile](#la-première-réponse). Chaque observation appelle un test différent.

## Parcours principal — De la découverte à l’expérimentation

| # | Notebook ou série | Ce qu'on y apprend | Public | Pour approfondir |
|---|---|---|---|---|
| 00 | [Parcours de contrôle qualité](00-Parcours-QA-OWUI.ipynb) | Recenser les scénarios, classer les résultats et proposer une règle de décision. | Découverte | [Mission et rapport attendu](00-Parcours-QA-OWUI.md) |
| 01 | [Découverte de Playwright](01-decouverte/01-Decouverte-QA-OWUI.ipynb) | Repérer le bouton de choix du modèle, ouvrir le menu et attendre une première option. | Découverte | [Du bouton à la liste](01-decouverte/README.md) |
| 02 | [Navigation et authentification](02-navigation-authentification/02-Navigation-Auth-QA-OWUI.ipynb) | Retrouver la session et reconnaître l’espace d’administration après une redirection. | Découverte | [Les deux onglets Général](02-navigation-authentification/README.md) |
| 03 | [Chat et réponse progressive](03-chat-streaming/03-Chat-Streaming-QA-OWUI.ipynb) | Saisir une question et choisir ce que le test peut exiger d’une réponse en cours. | Licence | [Lire le bon message](03-chat-streaming/README.md) |
| 04 | [Documents, outils et canaux](04-rag-tools-avances/04-RAG-Tools-QA-OWUI.ipynb) | Identifier les conditions d’un essai et chercher la trace d’utilisation d’une source. | Licence | [Interpréter les sauts](04-rag-tools-avances/README.md) |
| 05 | [Plusieurs instances et intégration continue](05-multi-tenant-ci/05-Multi-Tenant-CI-QA-OWUI.ipynb) | Distinguer une liste accessible, une ressource commune et une donnée réservée à une école. | Intégration | [Lire les assertions](05-multi-tenant-ci/README.md) |
| 06 | [Complément sur la mémoire et les dossiers](06-nouveautes-v0.10/06-Nouveautes-v0.10-QA-OWUI.ipynb) | Suivre ce qu’une conversation conserve et vérifier ce qui subsiste après un essai. | Après 03 et 05 | [Revenir à l’état initial](06-nouveautes-v0.10/README.md) |

## Approfondissements — Licence et master

### Le rapport de la veille

Dans le carnet d’introduction, cherchez la variable `rapport_exemple`. Chaque ligne représente un scénario dans un format simplifié. La fonction `qualifier` donne les résultats suivants.

| Résultat de l’exemple | Ce que vous pouvez en tirer | Ce qu’il reste à établir |
|---|---|---|
| Trois succès au premier essai | Les conditions écrites dans les tests ont été satisfaites. | Ces conditions couvrent-elles les demandes des enseignants ? |
| Une réussite après une nouvelle tentative | Le chat a fini par répondre. | Que montrait la première tentative au moment de l’arrêt ? |
| Deux scénarios sautés | Le scénario ne précise aucun nom de modèle local et le rapport indique que les outils MCP ne sont pas configurés. | Le modèle attendu figure-t-il au catalogue ? Une classe a-t-elle besoin de ces outils demain ? |
| Un échec | Le scénario d’administration n’a pas trouvé le bouton attendu. | Un administrateur peut-il toujours effectuer l’opération à la main ? |

La fonction range tous les sauts dans la catégorie `skip legitime`. Retirez la raison d’un saut dans une copie de l’exemple. Le classement reste le même. Essayez ensuite `qualifier({"status": "timedOut"})`. Ce statut que peut produire Playwright tombe dans la dernière branche de la fonction et devient un succès. Le classement a été écrit pour le petit échantillon de la cellule.

Les exercices vous demandent de compléter le comptage par module, le classement puis le verdict. Ajoutez un cas « à examiner » pour un statut inconnu et gardez la raison des sauts. Avant de proposer un seuil, imaginez deux rapports avec le même nombre de sauts. Dans l’un, il manque une fonction de démonstration facultative. Dans l’autre, personne n’a pu lancer la vérification qui concerne les documents de la classe.

### Au bon endroit, au bon moment

Le [premier fichier de tests](01-decouverte/01-decouverte.spec.ts) distingue la présence du bouton, celle de la liste et celle de sa première option. Un comptage juste après le clic peut rendre zéro pendant le chargement. Une assertion de visibilité laisse à l’interface le temps de faire apparaître l’élément attendu.

Attendre plus longtemps ne suffit pourtant pas toujours. Sur la version 0.11, un ancien lien vers les réglages pouvait apparaître quelques secondes avant de disparaître au profit d’une fenêtre à onglets. Un test rapide avait le temps de réussir sur cet écran transitoire. Dans la fenêtre stabilisée, « Général » désigne aussi bien les réglages personnels que ceux de l’administration. L’onglet « Authentification » aide à reconnaître le second espace.

Reprenez la ligne rouge du rapport fictif. Vérifiez le rôle du compte, la destination après redirection et le nom accessible de l’élément dans la langue du navigateur. Les [sélecteurs partagés](helpers/selectors.ts) indiquent quels repères les tests connaissent. Le [guide de diagnostic](TRIAGE-INFRA-VS-TEST.md) aide à départager un changement d’interface, une panne du service et une régression de l’application.

### La première réponse

Dans [les fonctions de dialogue](helpers/chat.ts), suivez le passage du clavier à la dernière bulle de l’assistant. L’éditeur riche TipTap reçoit des frappes après le clic. La fonction `waitForResponse` attend que le texte dépasse deux caractères après retrait des espaces extérieurs, puis attend encore une demi-seconde avant de le lire.

Imaginez que le modèle affiche « Hel », marque une pause, puis termine « lo ». Selon la durée de la pause, la recherche de `hello` peut échouer sur une réponse encore incomplète. À l’inverse, « I didn’t say hello » satisfait cette recherche. Et si le message arrive tout entier d’un coup, sa présence suffit à certains contrôles de diffusion progressive.

Pour reprendre le test, notez séparément l’apparition du premier texte, le changement de son contenu et la fin de génération annoncée par l’interface. Quelle observation permet de conclure que le texte a progressé ? Laquelle vous autorise à le comparer à la consigne ? Si vous demandez une modification, partez du message de l’utilisateur. Le dernier bouton « Modifier » de la page peut appartenir à l’assistant.

Le même raisonnement s’applique à un document joint. Dans le module 04, une réponse de plus de cinquante caractères peut satisfaire le test de recherche documentaire. Donnez plutôt à la classe un emploi du temps fictif, changez l’heure d’un cours dans une copie et comparez les réponses obtenues avec chaque version. Vérifiez l’heure, le passage retrouvé et la source annoncée. Prévoyez aussi un essai sans document.

### Les deux écoles

Une école propose les modèles A et B. L’autre propose B et C. Les deux catalogues ont la même taille. Pour une séance commune consacrée à B, cette différence importe peu. Pour la séance de demain, qui suppose A, elle devient décisive. Le [module 05](05-multi-tenant-ci/README.md) fait calculer ce qui manque de chaque côté.

Ouvrez ensuite le [scénario d’isolation](05-multi-tenant-ci/05-api-multi-tenant.spec.ts) évoqué au début. Repérez les appels à `expect`. Ils imposent que les listes de modèles des deux instances soient non vides. Plus bas, le contrôle d’accès entre les deux espaces écrit son résultat dans le journal. Ce résultat ne commande pas le verdict. De plus, la gestion d’erreur commune ne distingue pas un refus d’accès d’une indisponibilité du service.

**Le succès de ce scénario laisse donc l’isolation à établir.** Décrivez dans le rapport les ressources qui doivent être partagées et celles qui doivent rester privées. Si une seule instance était disponible, précisez quelle comparaison manque encore. Un lecteur doit pouvoir reconnaître l’écart entre une fonction absente de l’installation et une propriété qui n’a jamais été vérifiée.

### Après la dernière séance

Le complément 06 suit un souvenir puis un dossier de travail. Après avoir demandé la suppression du souvenir, le test relit la liste pour contrôler sa disparition. Pour le dossier, il s’arrête au succès annoncé par le service. Un bloc `finally` prévoit une tentative de secours dans certains cas. Si la suppression a été annoncée comme réussie et que le souvenir est encore présent, la relecture échoue et cette tentative ne se déclenche pas. Vérifiez les objets restants avant de rendre le compte de cours.

Dans la conversation longue, le code fictif `DELTA-42` fournit un autre témoin. Une dernière réponse non vide suffit au contrôle de longueur. La présence du code est consignée à part. Même un rappel exact ne permettrait pas, à lui seul, de savoir si le système a dû résumer l’historique pour poursuivre la conversation.

## Installation et prérequis

### Lire les carnets et recenser les tests

Pour les exercices Python, ouvrez le carnet d’introduction depuis le dossier de ce README et chaque carnet de module depuis son propre dossier. Python 3, sa bibliothèque standard et Jupyter suffisent. Aucun compte de cours n’est nécessaire à cette étape.

Lisez la ligne **Source** avant d’interpréter la colonne **Tests**. Quand le carnet ne peut pas obtenir la liste de Playwright, il compte les fichiers `.spec.ts`. Un seul fichier peut décrire plusieurs scénarios. Avec les dépendances disponibles, la commande `--list` recense les scénarios. La préparation commune `owui-setup` est comptée à part dans le tableau du carnet.

Pour obtenir ce second inventaire, utilisez [Node.js](https://nodejs.org/) 18 ou plus récent et npm depuis le dossier de ce README. Sur une copie de travail propre, les commandes suivantes installent les dépendances verrouillées, vérifient les types puis collectent les scénarios.

```bash
npm ci
npm run typecheck
npm run test:list
npx playwright test 03-chat-streaming --list
```

Le dernier appel isole le module de conversation. À ce stade, le moteur de langage n’a reçu aucun message. Les synthèses en Python qui suivent les inventaires dans les carnets sont des exemples construits pour apprendre à interpréter un rapport.

### Exécuter un parcours avec un compte de cours

Réservez les essais à des instances autorisées pour la formation, avec des données fictives. Certains scénarios envoient des messages à un modèle, publient dans un canal ou créent des objets persistants. Installez Chromium avec `npx playwright install chromium`. Si le fichier local `.env` n’existe pas encore, copiez le [gabarit](.env.example) sous ce nom.

| Expérience | Paramètres à vérifier |
|---|---|
| Ouvrir une session | `OWUI_URL`, `OWUI_EMAIL` et `OWUI_PASSWORD`. Vérifiez le rôle nécessaire avant les essais d’administration. |
| Interroger un modèle | `OWUI_CLOUD_MODEL` reprend le nom proposé par le sélecteur. `OWUI_LOCAL_MODEL`, `OWUI_PERSONA_MODEL` et `OWUI_REASONING_MODEL` conditionnent des scénarios particuliers. |
| Comparer deux espaces | `OWUI_TENANT2_URL`, `OWUI_TENANT2_EMAIL` et `OWUI_TENANT2_PASSWORD` désignent la seconde instance de cours. |
| Refaire un essai à l’identique | Notez la langue `PLAYWRIGHT_LOCALE` et le délai par test `PLAYWRIGHT_TIMEOUT` en millisecondes, ainsi que les versions du site et du modèle. |

La [configuration Playwright](playwright.config.ts) utilise un seul exécutant et prévoit une nouvelle tentative lorsque la variable `CI` est renseignée. Elle tolère les erreurs de certificat HTTPS pour l’environnement de cours. Vérifiez la destination avant toute connexion. La [préparation de session](fixtures/auth.setup.ts) utilise le navigateur et enregistre son état, y compris pour le projet qui contient les essais par API du module 05.

Commencez par le premier module sur l’instance de cours. Ouvrez ensuite le rapport local.

```bash
npx playwright test 01-decouverte --headed
npm run report
```

Pour une campagne complète, vérifiez au préalable les destinations, les droits et les conditions de nettoyage, puis lancez `npm test`. Les scripts de [`package.json`](package.json) permettent également de choisir un module. Les captures, vidéos et traces peuvent révéler ce qui a été saisi ou affiché. Gardez aussi le rapport et les fichiers de session en accès restreint.

<details>
<summary>Vérifier les exclusions Git et diagnostiquer les premières erreurs</summary>

Depuis le dossier de la série, vérifiez les [règles d’exclusion](.gitignore) et l’index. La première commande doit indiquer une règle pour chaque chemin. La seconde ne devrait retourner aucun fichier.

```bash
git check-ignore -v .env .auth/owui.json playwright-report/index.html test-results/.last-run.json
git ls-files -- .env .auth/ playwright-report/ test-results/ blob-report/
```

- **Un clic reste sans effet.** La fenêtre des nouveautés peut apparaître avec retard. Examinez `dismissModals` dans [le module de dialogue](helpers/chat.ts) et vérifiez quel élément recouvre la cible.
- **La connexion répond 429.** Relevez la fréquence des tentatives. Le projet de préparation permet de réutiliser une session, et les groupes de tests par API partagent leur connexion. Relancer toute la suite immédiatement peut prolonger l’incident.
- **L’API rend du HTML.** Vérifiez le type de contenu et la route appelée. Le [client de l’API](helpers/api.ts) conserve la barre oblique finale de plusieurs chemins pour éviter une redirection vers la page de l’application.
- **La réponse tarde.** Vérifiez d’abord que le modèle attendu est disponible et que son nom correspond au réglage. Comparez le temps avant le premier texte et le délai maximal du test. Le mode `npx playwright test 03-chat-streaming --debug` permet de suivre le scénario sur l’instance de cours.

</details>

### Lire une campagne ancienne

La note [0.9.1](WHATS-NEW-v0.9.1.md) situe le calendrier et les tâches planifiées. La note [0.10](WHATS-NEW-v0.10.md) explique les changements de mémoire et de dossiers ainsi que l’effet du mode d’appel d’outils sur certains modèles. Le complément 06 a été conçu pour la version 0.10.2.

Les carnets du parcours principal rapportent une revalidation en 0.11.0. La [note de campagne 0.11](WHATS-NEW-v0.11.md) indique qu’elle incluait aussi le complément. Elle relate notamment le lien transitoire des réglages et la confusion entre les commandes d’édition du message et de la réponse. Pour une autre version, consignez les changements de langue, de navigation et de configuration avant de comparer les résultats.

## Pour aller plus loin

*Niveau recherche.*

### La décision du lendemain

Le [projet final](00-Parcours-QA-OWUI.md) demande un rapport de certification après des essais sur deux instances. Reprenez d’abord le rapport fictif de la veille. Vous pouvez déjà décrire les conditions de reprise des essais. Pour autoriser l’ouverture aux deux classes, il vous manque notamment une vérification concluante de la séparation de leurs données.

Rédigez une ligne par engagement pris auprès des enseignants. Pour chacun, indiquez la version et l’espace concernés, l’observation attendue, le résultat de la première tentative, les reprises éventuelles et ce qui reste inconnu. Joignez le motif des sauts et votre diagnostic des échecs. Si vous proposez de différer le déploiement, précisez quelle observation vous ferait changer d’avis. Si vous l’autorisez sous conditions, dites quelle séance pourrait réellement avoir lieu.

Gardez enfin les temps des premières tentatives, y compris celles qui ont échoué. Comparez deux règles de décision sur le même historique. La première retient le dernier résultat de chaque test. La seconde exige que la classe obtienne une première réponse dans le temps prévu pour l’exercice. À partir de quelle fréquence de reprises ces deux règles vous conduisent-elles à des décisions différentes ?

## Ressources — Tous niveaux

- [Playwright](https://playwright.dev/) et [TipTap](https://tiptap.dev/) pour examiner les attentes du navigateur et l’éditeur de texte riche.
- [Open WebUI](https://github.com/open-webui/open-webui) et [protocole MCP](https://modelcontextprotocol.io/) pour retrouver la version et les fonctions proposées.
- [Parcours au navigateur d’AI Engine](../../AI-Engine-WordPress/05-Playwright-AI-Engine/README.md) et [Quand la vérification est verte et le système est cassé](../../../../../docs/reference/verification-verte-systeme-casse.md) pour étudier un contrôle qui réussit avant que l’interface ait fini de modifier l’état du site.
- [Vibe Coding](../../../Vibe-Coding/README.md) pour réfléchir au choix des cas témoins lorsqu’un assistant propose à la fois le code et ses tests.
