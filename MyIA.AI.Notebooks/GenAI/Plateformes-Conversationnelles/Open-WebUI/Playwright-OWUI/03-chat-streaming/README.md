# Playwright 03 — À quel moment le chat a-t-il répondu ?

[← 02 — Navigation](../02-navigation-authentification/README.md) · [↑ Playwright et Open WebUI](../README.md) · [04 — Documents et outils →](../04-rag-tools-avances/README.md)

La réponse commence par « Hel ». Une pause. Puis viennent « lo » et le reste de la phrase. Si le test lit la bulle pendant la pause, il a bien vu du texte et il peut pourtant échouer en cherchant « hello ».

Ce module prolonge le travail sur les attentes de Playwright. Pour tester une interface qui affiche la réponse au fil de sa production, il faut décider si l'on veut constater l'apparition d'un message, observer sa progression ou lire le résultat complet.

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture). Essayez d'abord les assertions du carnet sur quelques réponses inventées. Ouvrez ensuite [la fonction d'attente](#trois-caractères-et-une-pause). Terminez en imaginant une expérience qui sépare la vitesse de réponse de sa qualité.

## Parcours principal — Licence

| # | Notebook | Ce qu'on y apprend | Public | Pour approfondir |
|---|---|---|---|---|
| 03 | [Observer un chat en cours de génération](03-Chat-Streaming-QA-OWUI.ipynb) | Choisir le moment de la lecture, formuler une assertion tolérante et limiter un sélecteur au bon message. | Après les premiers tests d'interface | [Examiner le délai](#trois-caractères-et-une-pause) |

Dans le [premier scénario](03-chat-streaming.spec.ts), le modèle reçoit une phrase à répéter exactement. Le test convertit la réponse en minuscules et y cherche le fragment `hello`. « HELLO ! » convient. « I didn't say hello » aussi. Quelle propriété de la réponse voudriez-vous conserver en acceptant plusieurs formulations ?

## Approfondissements — Licence avancée

### Trois caractères et une pause

La [fonction de dialogue](../helpers/chat.ts) donne le focus à l'éditeur TipTap, simule la frappe au clavier et valide avec Entrée. `waitForResponse` attend la visibilité de la dernière bulle, puis interroge le contenu toutes les secondes. Dès que le texte débarrassé de ses espaces extérieurs dépasse deux caractères, elle attend encore 500 ms avant de le lire.

Un seul relevé positif suffit. Le scénario consacré à la diffusion progressive peut donc réussir avec une réponse arrivée d'un seul bloc. À l'inverse, une pause assez longue peut laisser lire une phrase inachevée. Dans le scénario du modèle local, le mode facultatif tolère l'expiration de l'attente de texte et permet d'inspecter ce qui est déjà affiché.

### Une action, deux messages

Le test d'édition cherche « Modifier » dans le dernier message **de l'utilisateur**. Chercher le dernier bouton de la page risquerait de sélectionner la réponse de l'assistant. Le contrôle s'arrête aux commandes « Enregistrer » et « Envoyer ». L'exercice consiste à les utiliser et à observer laquelle relance la génération.

Ailleurs, le fichier vérifie la visibilité d'un bloc de code, la présence de texte après régénération et, pour le modèle doté d'un rôle, une longueur minimale. Pour évaluer le respect du rôle, il resterait à définir un critère sur le contenu.

## Installation — tous niveaux

Prévoyez trois heures. Le carnet Python propose des exercices de comparaison, de classement et de reconnaissance des libellés de régénération. La sortie publiée s'appuie sur le fichier TypeScript, les dépendances Node étant absentes. Après [installation](../01-decouverte/README.md), utilisez `npx playwright test 03-chat-streaming --list` depuis le dossier de la série.

`npm run test:module3` envoie de vrais messages aux modèles configurés sur l'instance de test. Vérifiez les [options du projet](../.env.example). L'absence de modèle local ou de modèle doté d'un rôle peut laisser des scénarios de côté.

## Pour aller plus loin — Recherche

Le rapport simulé contient un cas instable qui réussit après une nouvelle tentative. Sur un exemple contrôlé, relevez le premier texte visible, la première modification ultérieure et la fin annoncée par l'interface. Quel relevé permet de départager une réponse lente et une réponse tronquée ?

## Ressources — tous niveaux

[Parcours](../00-Parcours-QA-OWUI.ipynb) · [Diagnostic des attentes](../TRIAGE-INFRA-VS-TEST.md) · [Changements en v0.11](../WHATS-NEW-v0.11.md)
