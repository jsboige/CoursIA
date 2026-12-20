# Playwright 06 — Qu'est-ce qui doit rester après le test ?

[← 05 — API et intégration continue](../05-multi-tenant-ci/README.md) · [↑ Playwright et Open WebUI](../README.md) · [Nouveautés de la version 0.10](../WHATS-NEW-v0.10.md)

Le test crée un souvenir, vérifie qu'il figure dans la liste et s'arrête sur une assertion en échec. La conversation suivante pourrait hériter de ce souvenir. Un test raté vient alors de changer les conditions du prochain essai.

Ce complément au [parcours principal](../00-Parcours-QA-OWUI.ipynb) cible Open WebUI 0.10.2. Il réunit l'observation du [chat](../03-chat-streaming/README.md) et la lecture des réponses de l'[API](../05-multi-tenant-ci/README.md). Vous allez suivre ce qui persiste entre deux requêtes, puis entre deux tours de conversation.

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture). Commencez par le cycle de vie d'un souvenir. Pour comparer les garanties de nettoyage, suivez [le dossier créé pour l'exercice](#supprimer-puis-relire). Pour étudier une conversation longue, examinez ce qui rend le dernier test vert.

## Parcours principal — Licence

| # | Notebook | Ce qu'on y apprend | Public | Pour approfondir |
|---|---|---|---|---|
| 06 | [Mémoire, dossiers et conversations](06-Nouveautes-v0.10-QA-OWUI.ipynb) | Vérifier une modification d'état, prévoir un nettoyage de secours et distinguer un comportement visible de sa cause. | Après les modules 03 et 05 | [Comparer les contrôles](#supprimer-puis-relire) |

Le carnet lit les [scénarios](06-nouveautes.spec.ts) et en affiche l'inventaire Playwright. Le bilan de six réussites et un saut qui suit est simulé. Les fonctions Python à compléter permettent d'explorer ce qui arrive quand le nettoyage normal a échoué, quand un champ manque ou quand une condition préalable fait défaut.

## Approfondissements — Licence avancée

### Supprimer puis relire

Le scénario de mémoire exige un identifiant et une valeur pour le champ `type`. Cette propriété est un indice du format introduit en version 0.10. Le test retrouve ensuite l'identifiant dans la liste, demande la suppression et relit la liste pour contrôler sa disparition.

Pour le dossier, la vérification s'arrête au succès renvoyé par la suppression. Imaginez un service qui accepte la demande et ne l'applique que plus tard. Lequel des deux scénarios pourrait révéler ce décalage ?

Dans les deux cas, le bloc `finally` tente la suppression si le code n'a enregistré aucun succès. Si le service a déjà annoncé un succès et que la liste contient toujours le souvenir, le test échoue sans réessayer. Même la tentative de secours peut échouer. Le repère `[pw-module06]` aide à retrouver les objets résiduels. Le partage d'un dossier entre comptes reste un exercice à écrire, même si le second compte est configuré.

### Une conversation peut continuer en oubliant le début

Le test d'affichage cherche un bloc de raisonnement ou son libellé. Sans modèle configuré, le scénario est sauté. Si le bloc est absent mais qu'une réponse arrive, le test peut aussi être sauté. Le contrôle porte sur l'affichage.

Dans la conversation suivante, le modèle reçoit le code fictif `DELTA-42`, répond à deux questions intermédiaires puis doit retrouver le code. Une réponse finale non vide suffit à satisfaire l'assertion de longueur. La présence du code est consignée dans le journal. Même un rappel exact laisserait ouverte une autre question. Le système a-t-il eu besoin de résumer le contexte pour tenir ces quatre tours ?

## Installation et précautions — tous niveaux

Le carnet fonctionne en Python sans instance. Pour recenser les scénarios après [installation](../01-decouverte/README.md), utilisez `npx playwright test 06-nouveautes-v0.10 --list` depuis le dossier de la série.

**La commande `npm run test:module6` écrit sur l'instance configurée.** Utilisez un compte de cours dédié et vérifiez les objets restants après l'essai. Le [fichier d'exemple](../.env.example) décrit les paramètres du compte et des modèles. Vérifiez notamment le modèle de conversation et l'option `OWUI_REASONING_MODEL` avant d'interpréter les sauts.

## Pour aller plus loin — Recherche

Établissez séparément le succès de l'échange, le rappel de l'information et le déclenchement de la compaction. Quelle donnée supplémentaire faudrait-il obtenir du service pour attribuer le rappel à une conversation effectivement résumée ?

## Ressources — tous niveaux

[Opérations sur la mémoire et les dossiers](../helpers/api.ts) · [Évolutions de l'interface en v0.11](../WHATS-NEW-v0.11.md) · [Historique des versions](https://github.com/open-webui/open-webui/blob/main/CHANGELOG.md)
