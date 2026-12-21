# Analyser un document avec Roo — D’où vient la baisse de latence ?

[↑ Projets avancés](../README.md) · [Passer d’un rapport à un ensemble de sources →](../assistant-recherche/README.md)

Le résumé du [rapport d’exercice](exemple-document.md) annonce une baisse de 42 % de la latence moyenne. Quelques pages plus loin, le lecteur rencontre deux tableaux de performances, plusieurs temps de réponse et différentes versions du système. Quelle paire de nombres suffit à retrouver le résultat ?

En suivant la piste des 42 %, vous apprendrez à demander à Roo une extraction que quelqu’un d’autre peut vérifier. Vous reprendrez ensuite le même chemin pour la recommandation de mise en production. Cette fois, la piste s’interrompt en cours de route.

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture).

- **Pour essayer**, cherchez le tableau d’origine avant de lire le calcul ci-dessous.
- **Pour analyser le rapport**, reliez chaque conclusion du résumé à une ligne, une colonne ou un paragraphe.
- **Pour comparer des documents**, gardez les unités, les versions et les conditions de mesure avec chaque valeur extraite.

## Parcours principal — Découverte

| Étape | Support | Ce qu'on y apprend | Trace à conserver |
|---|---|---|---|
| Délimiter la question | [Résumé du rapport](exemple-document.md) | Distinguer une mesure d’une recommandation. | Deux phrases à vérifier. |
| Retrouver la mesure | [Rapport, section 3.1.1](exemple-document.md) | Choisir le tableau qui compare les mêmes grandeurs. | Les cellules, leurs en-têtes et les unités. |
| Refaire le calcul | [Guide d’analyse](guide-analyse.md) | Choisir la référence et rendre compte de l’arrondi. | Le calcul annoté. |
| Vérifier le renvoi | [Rapport, sections 3 et 4](exemple-document.md) | Repérer une condition qui reste à établir. | Une question pour l’auteur du rapport. |

### Lire les en-têtes avant les valeurs

> Dans la section consacrée à la latence et au débit, relève les deux tableaux. Pour chacun, explique ce que représente une ligne. Repère les valeurs qui permettent de comparer la latence moyenne des deux versions. Recopie les intitulés d’origine et indique pourquoi tu les as retenus.

Le premier tableau distingue lecture, écriture et transaction. Sur la ligne de lecture, la colonne `p50` donne la médiane des temps observés pour cette opération. Dans le tableau comparatif, une ligne correspond à une solution et la colonne recherchée porte bien le nom de « Latence moyenne ».

La version 3.1 sert de référence. De 11,2 ms à 6,5 ms, la baisse est de 4,7 ms. Rapportée aux 11,2 ms de départ, elle vaut environ 41,96 %. L’arrondi du résumé se retrouve. Essayez le calcul en sens inverse. De quel pourcentage la latence de la version 3.1 dépasse-t-elle celle de la version 3.2 ?

### Suivre un renvoi qui manque sa cible

La recommandation du résumé renvoie aux configurations de la section 4.3 et pose une condition de sécurité en citant la section 3.7. Recherchez les deux titres dans le corps du document. La section 4.3 existe. La troisième partie se termine en 3.3, où il est bien question de sécurité.

Gardez le renvoi imprimé dans votre relevé et proposez la section 3.3 comme piste à confirmer. Même si l’auteur validait cette correction, quelle pièce faudrait-il encore obtenir pour établir que les problèmes signalés ont été résolus ?

## Installation — Une lecture locale en Markdown

Ouvrez une copie du rapport et du guide dans un répertoire de travail. Vous pouvez remplir votre relevé dans un éditeur et vérifier les variations à la calculatrice. Avec Roo Code, donnez accès à ces deux textes et demandez une réponse séparée du document étudié. Les chiffres, les références et les identifiants du rapport font partie du cas pédagogique. Leur présence dans le texte ne suffit pas à les authentifier.

## Approfondissements — Comparer des versions

Reprenez la colonne du débit maximal. Le tableau emploie la virgule comme séparateur de milliers dans `74,600` et `124,500` opérations par seconde. La hausse obtenue approche 67 %. Que deviendrait le pourcentage si un tableur interprétait les deux virgules comme des séparateurs décimaux ? Vérifiez aussi l’ordre de grandeur des valeurs absolues. Une variation correcte peut survivre à une erreur de conversion.

Sur une copie, déplacez le tableau et changez le titre de la section. Faites retrouver à Roo le même résultat. Une fiche qui associe version, grandeur, unité, intitulé de ligne et extrait du tableau résiste mieux à ce remaniement qu’un numéro de section isolé.

## Pour aller plus loin — Recherche

Comparez une extraction faite à partir du Markdown avec une extraction faite à partir du texte privé de ses colonnes. Relevez séparément les nombres perdus et les nombres correctement copiés mais rattachés à la mauvaise opération. Lequel de ces défauts un contrôle des seules valeurs laisserait-il passer ?

## Ressources — Tous niveaux

- [Extraction structurée, analyse critique et validation](guide-analyse.md)
- [Rapport complet, configurations et annexes](exemple-document.md)
- [Examiner les étapes d’une conversion de page avec Roo](../integration-outils/README.md)
