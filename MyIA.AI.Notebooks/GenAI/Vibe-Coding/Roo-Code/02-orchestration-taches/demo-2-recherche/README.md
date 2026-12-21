# Recherche et synthèse — Peut-on garder ce gris sur la page d’inscription ?

[← Planification](../demo-1-planification/README.md) · [Orchestration des tâches](../README.md) · [Outils de recherche web →](../recherche-web/README.md)

Sur la page de votre conférence, la date limite d’inscription apparaît en gris sur fond blanc. Un outil de mesure affiche un rapport de contraste de **4,5**. La personne qui prépare la page s’apprête à la publier. Celle qui a fait la mesure hésite. Son outil n’affiche qu’une décimale.

De quelle précision avez-vous besoin pour prendre la décision ? Vous allez mener une recherche avec Roo, retrouver les passages qui permettent de répondre et rédiger une note que l’équipe pourra vérifier sans refaire toute votre enquête.

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture).

- **Pour conduire l’enquête**, suivez le [parcours](#parcours-principal--découverte) en gardant sous les yeux les textes de référence.
- **Pour rédiger une recommandation**, comparez [les deux nuances de gris](#approfondissements--deux-gris-pour-un-même-affichage) et adaptez la conclusion au destinataire.
- **Pour relire une synthèse existante**, cherchez [ce que les références permettent de retrouver](#pour-aller-plus-loin--recherche) dans le corrigé du cours.

## Parcours principal — Découverte

La [fiche méthodologique](ressources/methodologie-recherche.md) propose quatre étapes sous le sigle QRIO. Une même question va nous servir à les parcourir.

| Étape | Travail à produire | Ce qu'on y apprend |
|---|---|---|
| Questions | Définir le texte concerné, le niveau de conformité et la décision à prendre | Limiter la portée de la conclusion |
| Recherche | Retrouver la recommandation et son explication | Reconnaître la fonction de chaque document |
| Information | Relever la règle, ses exceptions et la précision nécessaire | Conserver les conditions qui donnent son sens au chiffre |
| Organisation | Rédiger une décision avec ses références | Permettre à un autre lecteur de la contester |

### Délimiter la question

Supposons que la date figure dans le corps du texte, en caractères latins de 12 points, sans gras. Elle apporte une information indispensable aux visiteurs. Nous visons le critère de contraste minimal du niveau AA des WCAG 2.2. Ces précisions écartent déjà plusieurs interprétations de la question « cette page est-elle accessible ? ».

> Recherche le seuil de contraste qui s’applique à cette date. Identifie la version du texte, la section pertinente et les exceptions. Cherche ensuite comment traiter une mesure située juste sous le seuil. Pour chaque conclusion, cite le passage qui permet de la soutenir et indique ce qui reste à mesurer.

### Revenir aux textes

Commencez par le [critère 1.4.3 de la recommandation du 12 décembre 2024](https://www.w3.org/TR/2024/REC-WCAG22-20241212/#contrast-minimum). Le seuil est de **4,5 pour 1** pour le texte courant de notre exemple. Le paragraphe suivant mentionne aussi **3 pour 1**. Avant de le reprendre, ouvrez la [définition du texte de grande taille](https://www.w3.org/TR/2024/REC-WCAG22-20241212/#dfn-large-scale). Elle donne notamment les repères de 18 points ou de 14 points en gras. Notre date ne remplit aucune de ces conditions.

Ouvrez maintenant la [fiche explicative du critère](https://www.w3.org/WAI/WCAG22/Understanding/contrast-minimum.html). Cherchez `4.499` dans la page. Cet exemple précise qu’un rapport de 4,499 pour 1 reste en dessous de la limite. L’arrondir avant de le comparer au seuil conduirait à une décision erronée.

Notez ce que chaque lecture vous a apporté. La recommandation fixe le critère. La fiche éclaire son application à une valeur limite. Ces documents proviennent du même ensemble de travaux. Pour contrôler le calcul sur votre page, il reste à retrouver les couleurs réellement appliquées et à refaire la mesure.

## Installation — Constituer un dossier de sources

Un navigateur et un fichier `recherche.md` dans un dossier d’essai neuf suffisent pour cette étude. Si vous travaillez avec Roo Code, ouvrez ce dossier dans VS Code et vérifiez les [outils de recherche disponibles](../recherche-web/README.md). Vous pouvez aussi ouvrir vous-même les liens et travailler à partir de courts extraits, en conservant les URL.

Pour chaque affirmation, inscrivez le titre du document, sa version ou sa date de mise à jour, la date de consultation, le lien précis et la phrase qui justifie votre lecture. Gardez aussi les références écartées avec le motif de votre choix. Une page qui décrit le contraste renforcé de niveau AAA peut être exacte tout en répondant à une autre question.

## Approfondissements — Deux gris pour un même affichage

Considérez deux couleurs opaques sur un fond blanc uniforme `#FFFFFF`. Voici les rapports obtenus dans l’espace sRGB avec la formule des WCAG. Les valeurs de la colonne centrale sont présentées à quatre décimales pour faciliter la comparaison.

| Texte | Rapport sur blanc | Affichage à une décimale |
|---|---:|---:|
| `#777777` | 4,4781 | 4,5 |
| `#767676` | 4,5422 | 4,5 |

Avec les deux valeurs complètes, le choix est net. Le gris légèrement plus sombre, `#767676`, franchit le seuil. Le premier gris reste en dessous. Vous pouvez [refaire le calcul](../recherche-web/README.md) puis demander à un autre lecteur de vérifier la conclusion.

### Rédiger pour une personne qui va agir

> Pour la date en texte courant sur fond blanc, retenons `#767676`. Avec `#777777`, l’affichage arrondi masque un rapport inférieur à 4,5. Vérifions dans la page publiée que la feuille de style applique bien les deux couleurs mesurées.

Ajoutez le lien vers le critère et celui vers la note sur l’arrondi. Cette recommandation répond à une question circonscrite. L’accessibilité de toute la page reste à évaluer, y compris les autres états du formulaire.

La méthode des **5W1H** aide à préciser qui est concerné, ce que vous examinez, quand, où, pourquoi et comment. La grille **CRAAP** vous fait ensuite examiner l’actualité, la pertinence, l’autorité, l’exactitude et la finalité de vos sources. Appliquez-la à un article qui cite le seuil sans préciser le niveau. Quelle information manque pour décider si vous pouvez vous en servir ?

## Pour aller plus loin — Recherche

Le [corrigé sur l’intelligence artificielle](../../Corrections/02-orchestration-taches/demo-2-recherche/recherche.md) rassemble des applications et des prévisions pour 2025. Sélectionnez une prévision et reformulez-la comme une question observable à une date donnée. Le texte permet-il de retrouver la publication qui a motivé la prévision ? De quelles données auriez-vous besoin pour savoir ce qui s’est produit depuis ?

La [version enrichie](../../Corrections/02-orchestration-taches/demo-2-recherche/recherche%20copy.md) décrit aussi des méthodes de collecte. Pour la [tâche 2](../taches-demo.md), allez jusqu’à relier trois affirmations aux passages qui les étayent. Identifiez les sources qui reprennent une même publication, puis cherchez une observation indépendante. Signalez une incertitude qui pourrait encore changer la conclusion.

## Ressources — Tous niveaux

- [Méthodologie et plans de synthèse](ressources/methodologie-recherche.md) pour passer de la note de décision au rapport professionnel ou à la revue académique.
- [Guide d’animation](docs/guide-agent.md) pour organiser le cadrage et la restitution.
- [Recherche web](../recherche-web/README.md) pour suivre un résultat du moteur jusqu’au texte original et vérifier le calcul de contraste.
