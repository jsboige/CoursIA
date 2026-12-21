# Chercher avec Roo — Combien de cas derrière une moyenne ?

[↑ Projets avancés](../README.md) · [← Vérifier un seul rapport](../analyse-documents/README.md) · [Préparer une veille →](../integration-outils/README.md)

La [synthèse sur les architectures Zero Trust](exemple-synthese.md) annonce 47 sources. Sa méthode en classe neuf parmi les études de cas. Pourtant, la partie consacrée aux effets mesurés s’appuie sur 28 études de cas. Un même rapport pourrait très bien décrire plusieurs déploiements. Où trouver la correspondance qui permettrait de le vérifier ?

Avec Roo, vous allez remonter d’une phrase de synthèse aux documents et aux observations qu’il faudrait réunir pour pouvoir la signer. Vous pourrez alors écrire une réponse utile même si une partie des pièces manque.

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture).

- **Pour une lecture rapide**, refaites le compte des sources dans la dernière section de la synthèse.
- **Pour examiner une moyenne**, cherchez ce qui a été compté, mesuré et comparé dans chaque cas.
- **Pour lancer votre propre recherche**, fixez les critères de sélection avant la première requête et gardez la trace des exclusions.

## Parcours principal — Découverte

| Étape | Support | Ce qu'on y apprend | Document à produire |
|---|---|---|---|
| Choisir une question | [Méthode proposée pour Roo](methodologie-recherche.md) | Définir la population, la période et la mesure qui nous intéressent. | Une question à laquelle les sources pourraient répondre. |
| Inventorier | [Méthodologie de la synthèse](exemple-synthese.md) | Distinguer une publication d’un cas observé. | Un relevé des sources annoncées. |
| Examiner une affirmation | [Résultats de la section 2.2](exemple-synthese.md) | Repérer les données nécessaires pour refaire un calcul. | Une ligne par affirmation. |
| Rédiger | [Étapes de synthèse et de validation](methodologie-recherche.md) | Préciser jusqu’où va la conclusion. | Un paragraphe accompagné de ses réserves. |

### Refaire le compte

Additionnez les catégories de la dernière section. Les 18 études académiques, 12 rapports techniques, 9 études de cas et 8 analyses d’incidents donnent bien 47. Pour passer de ce décompte aux 28 cas, il faudrait pouvoir ouvrir chaque document retenu et identifier les observations qu’il apporte. Deux publications peuvent aussi décrire le même déploiement.

> Travaille uniquement sur l’exemple fourni. Pour chaque affirmation du résumé, donne le passage où elle réapparaît, la source primaire identifiée, la méthode de calcul et la principale incertitude. Quand un élément manque, laisse la case ouverte et écris ce que tu demanderais pour la remplir.

### Peser les mots du résumé

Prenez la baisse moyenne annoncée du temps de détection. La section 2.2 donne une valeur agrégée de 42 %. Pour la retrouver, il faudrait connaître, pour chaque cas, les durées avant et après le changement et la règle de pondération. La moyenne des baisses relatives donne-t-elle le même poids aux organisations que la variation d’une moyenne calculée sur tous les incidents ?

Le fichier offre un exemple de rédaction. Il manque la bibliographie détaillée et les observations individuelles. Le graphique sur la maturité renvoie à `example.com`. Vous pouvez donc rapporter ce que l’exemple affirme, en indiquant sa provenance. Pour estimer un effet sur le terrain, la collecte reste à faire.

## Installation — Commencer avec les deux textes

Placez une copie de la synthèse et de la méthode dans un dossier de travail. Un éditeur Markdown suffit pour le relevé. Dans Roo Code, limitez le premier essai à ces fichiers afin de voir ce qu’ils établissent à eux seuls. Le nom `PRISMA-R` désigne ici la démarche proposée dans le guide. Décrivez précisément les opérations réalisées si vous utilisez cette démarche dans une revue de littérature.

## Approfondissements — Constituer un corpus que l’on peut relire

Choisissez une période et une définition du temps de détection. Consignez chaque requête, sa date, les références candidates et le motif d’inclusion ou d’exclusion. Donnez ensuite à chaque déploiement un identifiant distinct de celui de la publication. Vous pourrez relier deux articles au même cas sans compter deux fois ses incidents.

Si deux études aboutissent à des résultats opposés, relisez leurs définitions. L’une mesure-t-elle le temps écoulé jusqu’à la première alerte et l’autre jusqu’à sa confirmation ? Conserver deux lignes dans le relevé peut faire apparaître une différence que la moyenne aurait masquée.

## Pour aller plus loin — Recherche

Le texte associe la maturité de l’organisation à la réduction des incidents. Imaginez que les équipes les mieux dotées adoptent aussi plus tôt le dispositif étudié. Quelles données permettraient de distinguer le rôle des moyens disponibles de celui du déploiement ? Indiquez la comparaison à conduire avant d’employer un verbe qui exprime une cause.

## Ressources — Tous niveaux

- [Construire une recherche avec SearXNG](../../02-orchestration-taches/recherche-web/searxng.md)
- [Examiner le texte extrait avec JinaNavigator](../../02-orchestration-taches/recherche-web/jinavigator.md)
- [Passer d’une page à une synthèse avec plusieurs outils](../integration-outils/exemples-integration.md)
