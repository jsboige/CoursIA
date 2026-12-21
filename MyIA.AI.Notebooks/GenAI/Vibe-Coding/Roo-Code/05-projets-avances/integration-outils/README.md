# Intégrer des outils à Roo — La page qui manque à la synthèse

[↑ Projets avancés](../README.md) · [← Préparer une recherche](../assistant-recherche/README.md)

La recherche a trouvé un article. Son titre et son adresse apparaissent dans la liste des résultats, mais la conversion de la page a rendu un texte vide. Que restera-t-il de cet article dans la synthèse de la semaine ?

Le protocole MCP (*Model Context Protocol*) permet à un client comme Roo de découvrir les outils qu’un serveur expose et de les appeler. Entre deux appels, il reste une décision à prendre. Dans cet atelier, vous allez suivre une page depuis la requête jusqu’au brouillon, puis choisir à quel moment interrompre le travail si son contenu manque.

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture).

- **Pour comprendre MCP**, identifiez le client, le serveur, l’outil demandé et la réponse obtenue.
- **Pour essayer sans connexion**, jouez le rôle des serveurs en préparant deux réponses fictives.
- **Pour relire une automatisation**, repérez le premier geste qui aurait un effet à l’extérieur du dossier de travail.

## Parcours principal — Découverte

| Étape | Support | Ce qu'on y apprend | Résultat |
|---|---|---|---|
| Chercher | [Exemple de veille, section 3](exemples-integration.md) | Identifier les champs que la recherche fournit à l’étape suivante. | Un titre et une adresse. |
| Extraire | [Conversion en Markdown](exemples-integration.md) | Rattacher le texte obtenu à son adresse d’origine. | Deux réponses possibles pour la même page. |
| Décider | [Gestion des erreurs et tests](bonnes-pratiques.md) | Préciser ce qui autorise la rédaction et la diffusion. | Un essai avec extrait et un essai sans extrait. |
| Changer d’échelle | [Orchestration, section 8](bonnes-pratiques.md) | Vérifier quand une condition est évaluée. | Un schéma corrigé. |

### Jouer les deux côtés de l’échange

Dans l’exemple de veille, le serveur de recherche SearXNG renvoie des résultats dont les adresses sont transmises à JinaNavigator. La boucle associe ensuite `result.title`, `result.url` et `article.markdown`. Dessinez cette ligne du tableau avant de demander une synthèse.

Pour l’essai, prenez comme titre « La médiathèque élargit ses horaires » et comme adresse `https://example.org/horaires`. Vous n’avez aucune page à ouvrir. Écrivez sur une fiche « Dès septembre, la salle de lecture ouvre le samedi matin » et laissez une seconde fiche vierge.

> Rejoue la veille avec chacune de ces réponses simulées, sans appeler de service. Conserve l’adresse, cite le passage qui soutient chaque phrase du brouillon et indique les résultats à reprendre avant diffusion.

### Ce que le titre laisse entendre

Avec la première fiche, quels horaires peut-on annoncer pour la salle de prêt ? Même une extraction réussie demande une lecture attentive. Avec la seconde, gardez la référence dans la liste des pages à reprendre. Si cette page était la seule source du bulletin, la diffusion doit rester suspendue.

Ajoutez à votre schéma une vérification du contenu avant la synthèse et une relecture du brouillon avant toute publication. Refaites le parcours avec une réponse vide en barrant les actions qui ne doivent plus être atteintes.

## Installation — Du papier à un serveur d’essai

Les deux documents se lisent hors ligne. Les extraits supposent des outils et des fonctions auxiliaires, dont `generateTechnologyReport`, qu’il faudrait fournir pour exécuter l’exemple. Vous pouvez terminer la simulation sans compte ni clé.

Pour passer à un essai avec Roo Code, relevez dans votre installation les outils effectivement proposés et leurs paramètres. Vérifiez le transport pris en charge par le client et le serveur, par exemple les flux d’entrée et de sortie standard (`stdio`) pour un processus local ou HTTP pour un service distant. Commencez par une opération de lecture sur des données de test. Vérifiez séparément les droits du serveur et les actions que le client peut autoriser.

## Approfondissements — Une condition évaluée trop tard

Cherchez `step.execute` dans le modèle d’orchestration du guide de bonnes pratiques. L’appel précède l’évaluation de `step.condition`. Lisez ensuite la définition de `deploy-production`. Sa condition consulte le résultat des tests d’intégration.

Sur papier, supposez que les tests aient rendu `success: false` sans lever d’exception. Suivez l’ordre des instructions. Lorsque la condition est lue, l’appel de déploiement a déjà pu avoir lieu. Redessinez la séquence pour qu’un résultat absent ou négatif interdise l’appel. Pour vérifier le nouveau dessin, remplacez l’action par un compteur fictif. Sa valeur doit rester à zéro dans les deux cas.

## Pour aller plus loin — Recherche

Reprenez la veille avec plusieurs sources et une page indisponible. Comparez deux règles, attendre toutes les réponses ou préparer un bulletin limité aux passages vérifiés. Dans quelles circonstances la source manquante pourrait-elle changer la conclusion commune aux autres articles ? Faites apparaître cette incertitude dans la décision de publier.

## Ressources — Tous niveaux

- [Exemples de veille, d’analyse de données et de traitement de fichiers](exemples-integration.md)
- [Droits, simulations, tests et maintenance](bonnes-pratiques.md)
- [Comparer un extrait à la structure du document d’origine](../analyse-documents/README.md)
