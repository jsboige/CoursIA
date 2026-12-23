# Groupe I2 — où porte un contre-argument ?

[↑ Analyse de l’argumentation](../README.md) · [Ouvrir le carnet ASPIC+](I2_Contre_arguments_ASPIC.ipynb) · [Lien vers la restitution orale](slides_groupe_I2.txt)

Un témoin affirme avoir reconnu quelqu’un. On peut contester son récit, produire un alibi ou expliquer pourquoi, dans ces circonstances, une reconnaissance ne suffit pas à conclure. Les trois objections fragilisent la même accusation. **En quoi diffèrent-elles si l’on doit ensuite défendre un autre argument fondé sur le même témoignage ?**

Cette production autonome du groupe I2 se lit hors du parcours principal d’[ArgumentAnalysis](../README.md) : elle ne prolonge aucun de ses parcours et ne dépend d'aucune de ses sous-séries. Ce dossier n'annonce ni série de carnets ni numérotation. Le cas est fictif. Il sert à mettre en relation deux façons d’étudier un désaccord. ASPIC+ permet d’ouvrir un argument pour voir comment sa conclusion a été obtenue. Le graphe d’attaques permet ensuite de chercher quelles positions peuvent se défendre ensemble. Savoir lire une implication et suivre une flèche suffit pour entrer dans les figures. Un peu de Python permet de modifier le cas.

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture). Chaque lecture repart de la même accusation.

- **Découvrir** · Repérez les [trois objections à A7](#trois-objections-à-un-même-argument) sur le schéma.
- **Approfondir** · Suivez le passage [des objections aux extensions](#du-graphe-aux-extensions) et comparez les deux premières lignes de la carte des conclusions.
- **Explorer** · Cherchez [ce qui change quand on simplifie le graphe](#pour-aller-plus-loin--recherche).

## Trois objections à un même argument

Le [carnet de contre-argumentation](I2_Contre_arguments_ASPIC.ipynb) appelle `t` le témoignage et `d1` la règle qui permet d’en tirer la conclusion `coupable`. L’argument construit par ce chemin s’appelle `A7`. La règle est *défaisable*. Elle autorise le passage à la conclusion tant qu’une objection pertinente ne vient pas le remettre en cause.

![Trois objections visent respectivement la prémisse, la règle de déduction révisable et la conclusion.](assets/readme/objections.png)

| Objection produite | Cible dans A7 | Ce que l’objection laisse ouvert |
|---|---|---|
| A9 conclut `!t` (*undermine*) | La prémisse ordinaire, le témoignage | Il peut exister une autre source à l’appui de la conclusion. |
| A10 conclut `!coupable` (*rebut*) | La conclusion obtenue par une règle défaisable | L’objection peut viser plusieurs arguments qui aboutissent à cette conclusion. |
| A11 conclut `!d1` (*undercut*) | L’application de la règle nommée `d1` | On peut conserver le témoignage et refuser le passage de ce témoignage à l’accusation. |

Le symbole `!` note la négation. Pour éprouver la différence, sélectionnez **A8** dans l’explorateur de cibles. Cette seconde voie vers `coupable` part de l’axiome `adn` et emprunte la règle `d2`. A10 atteint encore la conclusion. A9 et A11 visaient des pièces absentes de ce second raisonnement. Il faut une objection propre à `d2`, ici A12, pour contester cette inférence à son tour.

## Approfondissements — Licence avancée

### Du graphe aux extensions

Le moteur construit 16 arguments à partir de la base de connaissances. Il relève 17 attaques. Une flèche peut se prolonger dans le raisonnement au sens suivant. Si un argument reprend A7 pour en déduire `punissable` par une règle stricte, la fragilité de A7 demeure dans l’argument plus long. Dans la table du carnet, A11 atteint ainsi A7 et A14.

Une **extension** est un ensemble d’arguments retenus ensemble selon un critère d’acceptabilité. Commencez par écarter les ensembles où un membre en attaque un autre. Demandez ensuite si chaque attaque venue de l’extérieur contre un membre reçoit une réponse de l’ensemble. Un ensemble qui remplit ces conditions est *admissible*. Pour aller plus loin, le carnet compare plusieurs sémantiques.

| Sémantique | Critère de lecture | Extensions calculées sur ce cas |
|---|---|---|
| Complète | L’ensemble est admissible et contient tous les arguments qu’il défend. | 9 |
| Fondée (*grounded*) | C’est la plus petite extension complète pour l’inclusion. | 1 |
| Préférée | Aucun ensemble admissible strictement plus grand ne la contient. | 4 |
| Stable | L’ensemble est sans conflit et attaque tout argument qu’il laisse dehors. | 4 |

La sortie de la section 3.2 donne bien **quatre extensions stables**. Dans ce cas, chacune correspond à une façon de résoudre les désaccords qui subsistent. La lecture fondée, elle, maintient des indécisions. Prenez l’ensemble vide pour vérifier la nuance entre *admissible* et *complet*. Il n’a aucun membre à défendre mais omet les arguments qui ne subissent aucune attaque.

![Le soutien de « coupable » est absent partout. Celui de sa négation apparaît dans certaines extensions complètes, préférées et stables.](assets/readme/statuts.png)

La carte passe des arguments aux **conclusions**. Pour chaque extension, on cherche si l’un au moins de ses arguments soutient la formule. L’acceptation *crédule* demande au moins une extension favorable. L’acceptation *sceptique* exige un soutien dans toutes les extensions considérées. Pour distinguer les deux situations sur la carte, le carnet réserve la couleur jaune et l’étiquette « crédule » aux formules soutenues dans certaines extensions seulement. Dans les quatre extensions stables, A11 et A12 bloquent les deux voies vers `coupable`. Pourtant A10, qui soutient `!coupable`, ne figure que dans deux d’entre elles. **Écarter l’accusation ne suffit donc pas à faire accepter sa négation.** Ce résultat décrit la théorie construite pour l’exercice et ne tranche aucune affaire juridique.

[Sources des deux figures](assets/readme/MANIFEST.md)

## Installation — tous niveaux

Les figures et les listes d’extensions sont lisibles sans exécution. Pour manipuler les sélecteurs, ouvrez le carnet dans Jupyter avec un noyau Python. Les premières cellules localisent [`argumentation_lib`](../argumentation_lib/) dans le dépôt et démarrent la machine virtuelle Java utilisée par TweetyProject via JPype. Conservez l’arborescence du dépôt. La sortie enregistrée utilise un JDK 17.

L’[environnement de la série](../requirements.txt) peut être préparé avec le [script pour Linux et macOS](../scripts/setup_argumentanalysis_env.sh) ou [celui pour PowerShell](../scripts/setup_argumentanalysis_env.ps1). Dans le noyau retenu, vérifiez la disponibilité de pandas, NetworkX, Matplotlib et ipywidgets. Les sélecteurs permettent de changer d’argument, de cible, de sémantique et de conclusion. Le raisonnement formel de cet exercice ne demande aucun appel à un modèle de langage.

## Pour aller plus loin — Recherche

Le dernier exemple construit à la main un graphe abstrait de sept arguments et neuf attaques. Il donne une seule extension pour chacun des critères étudiés. Peut-on attribuer cet écart à la disparition de la structure interne des arguments ? Le nombre de sommets et les attaques ont aussi changé. Pour isoler l’effet de l’abstraction, conservez exactement les sommets et les flèches du premier graphe, masquez les prémisses et les règles, puis posez deux questions. Peut-on encore calculer les extensions ? Peut-on encore expliquer pourquoi A11 atteint A7 et épargne A8 ?

## Ressources — tous niveaux

Le [support de restitution](slides_groupe_I2.txt) renvoie à la présentation du groupe. Pour situer la construction des règles, voir Modgil et Prakken, *The ASPIC+ framework for structured argumentation: a tutorial* (2014), et la bibliographie du [parcours d’analyse de l’argumentation](../README.md).
