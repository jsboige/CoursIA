> REFERENCE — vivante — première rédaction 2026-12-08

# Cadre conceptuel de l'humour — posé avant toute nouvelle mesure

Lane `myia-po-2027:CoursIA`. Suite de deux Concerns du mainteneur — [#14458, 03/09](https://github.com/jsboige/CoursIA/issues/14458#issuecomment-5525030620) et [#30657, 07/12](https://github.com/jsboige/CoursIA/issues/30657#issuecomment-7496270312) — et du recadrage du coordinateur : **le cadre d'abord, la mesure ensuite**.

Ce document ne mesure rien. Il dit ce que le dépôt entend par humour, ce que la phrase de Schmidhuber demande exactement, quelles dimensions sont en jeu, et ce qu'un instrument peut ou ne peut pas en voir. Aucun indicateur nouveau n'y est introduit.

## 1. Pourquoi ce document existe

Deux tentatives ont mesuré avant d'avoir défini. La première (#14458, septembre) a renommé le carnet en « Étage 0 lexical » et converti la chronologie demandée en taxonomie ; le mainteneur demandait une **colonne vertébrale** — suivre ce qu'un enfant trouve successivement drôle — et a reçu un étiquetage. La seconde (ICT-35e, #30657) a mesuré une différence de longueur entre une chute drôle et sa neutralisation, et a conclu « non concluant » sur un instrument qui, par construction, ne pouvait pas voir l'effet.

Le défaut commun n'est pas l'erreur de mesure : c'est d'avoir traité comme une propriété du **texte** ce que la théorie définit comme une relation entre un **observateur** et un texte.

## 2. La phrase, lue à la source

Schmidhuber, *Driven by Compression Progress* (arXiv 0812.4360v2), §2.16 « Jokes and Other Sources of Fun », page imprimée 12 :

> Just like other entertainers and artists, comedians also tend to combine well-known concepts in a novel way such that the observer's **subjective** description of the result is shorter than the sum of the lengths of the descriptions of the parts, due to some **previously unnoticed** regularity shared by the parts.

Trois conséquences, toutes portées par ce seul paragraphe :

1. **La description est subjective** — celle de l'observateur, avec son savoir et son compresseur. Un même texte lu par deux observateurs ne donne pas deux fois la même longueur.
2. **Le gain vient d'une régularité jusque-là inaperçue** par cet observateur. Ce n'est pas la brièveté du résultat qui compte, c'est l'écart entre le coût des parties décrites séparément et le coût du tout décrit ensemble.
3. **La récompense est le progrès, pas le niveau.** Le §2.4 définit l'intérêt comme la **dérivée première** de la compressibilité subjective : ce qui est déjà assimilé ennuie, ce qui restera incompressible n'attire pas. Le §2.16 le redit par l'analogie du rire : les rires d'une blague et ceux d'un enfant qui tient debout pour la première fois, ou de l'adulte qui progresse au jonglage, relèvent du même signal de progrès.

Une conséquence pratique : la même blague cesse d'être drôle quand la régularité est acquise. Un instrument qui mesure une propriété fixe du texte ne peut pas rendre compte de cette disparition ; un instrument qui mesure un gain **relatif à l'état de l'observateur** le peut.

## 3. Ce que ce dépôt appelle humour (définition de travail)

Un texte humoristique est un texte qui, compris par un observateur donné, produit chez lui un **gain de régularité** — le plus souvent par **résolution d'une incongruité** — et dont la production ou la réception s'accompagne d'un **plaisir** lié à ce gain.

Trois choses sont nommées dans cette définition, et deux seulement sont dans le texte :

- **le texte** : le support, avec sa syntaxe et son lexique ;
- **l'observateur** : un compresseur avec un savoir du monde, un état de maturation et une histoire ;
- **la relation** : ce que la blague fait entre celui qui la dit et celui qui la reçoit — connivence, auto-dérision, félicité partagée.

Un instrument qui ne lit que le texte peut espérer approcher le premier terme et, au mieux, une approximation du deuxième. Le troisième lui est structurellement étranger.

## 4. La boussole des stades — ce qui change avec la maturation

La chronologie demandée en septembre n'est pas une liste de types de blagues : c'est la suite des **classes de régularité qu'un observateur apprend à compresser**, dans l'ordre où son compresseur devient capable de les acquérir. Ce que Schmidhuber fournit, c'est l'axe ; ce qu'il ne fournit pas, c'est le calendrier.

L'axe, tel que la théorie le contraint :

| État de l'observateur | Effet prédit |
|---|---|
| régularité **pas encore** acquise, mais apprenable | gain maximal — c'est là que se logent le rire et l'intérêt |
| régularité **déjà** acquise | ennui — la blague « ne fait plus rien » |
| donnée trop arbitraire, ou régularité hors d'atteinte | pas de gain — la blague tombe à plat, ou paraît absurde |

Grille de lecture proposée, à vérifier contre la littérature développementale (voir §7) :

| Palier | Classe de régularité | Ce que l'observateur doit déjà savoir | Ce que le texte doit faire |
|---|---|---|---|
| 1 | perceptive et sensori-motrice | que l'objet continue d'exister, qu'une apparition/disparition est réversible | surprendre une attente perceptive |
| 2 | de scénario | qu'un récit a une fin attendue | renverser l'attente narrative |
| 3 | lexicale et sémantique | le sens courant des mots, la possibilité d'un second sens | faire cohabiter deux sens sous une même forme |
| 4 | de monde partagé | les usages d'un groupe (un langage, un métier, une époque) | faire de la blague un signe d'appartenance |
| 5 | sociale et réflexive | les normes, les tabous, le second degré | se moquer de soi ou du groupe, sans rompre le lien |
| 6 | formelle et méta | les règles d'un jeu, d'un formalisme, d'une énigme | faire de la résolution elle-même le plaisir |

Deux précautions, et elles sont décisives :

- **Cet ordre est une hypothèse de lecture, pas un résultat.** Aucun âge, aucune borne, aucun effectif n'est affirmé ici : la littérature développementale sur l'humour n'est pas archivée au gisement (voir §7), et la règle du dépôt interdit d'attribuer ce qu'on n'a pas lu dans une copie archivée.
- **Les paliers ne sont pas des cases.** Une même blague en traverse plusieurs : « Oct 31 == Dec 25 » demande le palier 4 (le monde des développeurs), le palier 3 (le double sens des abréviations) et le palier 6 (l'énigme formelle). C'est précisément pour cela qu'un instrument réglé sur le seul palier 3 ne pouvait pas la voir.

Le cas du mainteneur est instructif et il le dit lui-même : cette blague est « une prouesse de compression pure », sans charge affective ni portée cathartique. C'est le cas **le plus favorable** à un instrument textuel — et l'instrument a échoué dessus. Les paliers 5 et 6, où vit l'humour qu'il préfère, sont plus loin encore.

## 5. Les dimensions en jeu, et ce qu'un instrument textuel peut en voir

| Dimension | Ce qu'elle est | Visible d'un texte seul ? |
|---|---|---|
| **compression** | le gain de régularité : coût des parties séparées moins coût du tout | oui, **à condition** que le compresseur ait le savoir du monde requis — c'est la quantité de Schmidhuber |
| **compressibilité** | la brièveté du résultat | oui, et c'est trompeur : c'est ce qu'ICT-35e mesurait, corrélé `+1,000` à la longueur |
| **incongruité et résolution** | l'attente déçue, puis réinterprétée | partiellement : un modèle de langue donne un signal de surprise, pas la résolution ; l'incongruité est citée comme fondement théorique par la littérature de détection (Horvitz et al. 2024, p. 856, renvoyant à Hutcheson 1750 et Morreall 2023) |
| **monde partagé et connivence** | la blague comme signe d'appartenance à un groupe | non : il faut un modèle de la population qui la reçoit |
| **singularité donnée à voir** | ce que la blague dit de celui qui la dit, en auto-dérision | non : c'est un acte, pas une propriété du texte |
| **félicité partagée** | le rire comme acte social, la récompense partagée | non : il faut l'interaction, pas le texte |

Les trois dernières sont **relationnelles**, au sens du §3 : elles ne sont pas des propriétés du texte seul. Un nombre de branches, une synergie entre dimensions ou un score composite ne les fera pas apparaître — d'où le refus de tout nouvel indicateur avant que le cadre soit posé.

## 6. L'échelle des instruments, du plus faible au plus fidèle

1. **Compteur de longueur** — ce que mesurait ICT-35e. Mesure la compressibilité du résultat, confondue avec la longueur. Degré zéro.
2. **Surprise sous un modèle de langue** (perplexité de la chute, écart au contexte) — mesure une incongruité, pas un gain : une chute absurde maximise la surprise et n'est pas drôle.
3. **Gain de régularité partagée** — coût des faits décrits séparément moins coût des mêmes faits sachant le setup et la chute. C'est la quantité que la phrase de Schmidhuber définit, et la dérivée du §2.4 si on la mesure contre l'état antérieur de l'observateur.
4. **Incongruité puis résolution** — exige un modèle en deux temps : l'attente déçue, puis la réinterprétation qui rend le tout plus compressible que les parties.
5. **Dimensions relationnelles** — hors d'atteinte d'un texte seul. Demandent des données de population (qui rit de quoi) ou d'interaction (qui le dit à qui).

Le prochain pré-enregistrement doit viser le **niveau 3**, avec un observateur dont on peut montrer qu'il possède le savoir du monde requis et qu'il n'a pas vu la blague. Viser le niveau 4 sans le 3 serait refaire l'erreur d'ICT-35e avec un instrument plus gros.

## 7. Ce qui manque, et qui est demandé au registre

La boussole du §4 a besoin de la littérature développementale sur l'humour (ce qu'un enfant trouve drôle, dans quel ordre, à quel âge). **Aucune copie de cette littérature n'est au gisement** : une recherche par auteur et par titre dans `G:\Mon Drive\MyIA\IA\Bibliographie IA` ne rend rien sur les stades de développement de l'humour. Conformément à la règle bibliographique du dépôt, aucun palier ne reçoit d'attribution tant que la copie n'est pas archivée et lue.

Une demande de dépôt est portée au registre des questions user. En attendant, le §4 reste une grille de lecture déclarée comme telle — pas une taxonomie attribuée.

## 8. Ce que le prochain pré-enregistrement devra respecter

1. **Observateur avec savoir du monde**, et preuve qu'il n'a pas vu la blague.
2. **Mesure d'un gain**, jamais d'un niveau : la différence entre les deux est celle entre le §2.4 et un compteur de bits.
3. **Contrôles appariés** : longueur égale entre les variantes, chutes permutées entre blagues, et une réécriture de contrôle de même longueur.
4. **Prédiction falsifiable** : le gain d'une chute drôle doit dépasser celui de sa neutralisation et celui de la réécriture de contrôle ; à longueur égale.
5. **Portée écrite d'avance** : ce que la mesure laisse hors champ (les dimensions relationnelles du §5) est dit dans le sceau, pas découvert après.

## 9. Ce que ce document ne fait pas

- Il n'ajoute aucune mesure et ne déplace aucun seuil.
- Il ne remplace pas le cadre par un indicateur : le refus d'un score composite ou d'un compte de branches reste entier.
- Il n'attribue aucune source non archivée ; les deux références citées sont lues dans leur copie du gisement.

## Sources lues pour ce document

- Schmidhuber, *Driven by Compression Progress* (2009), §2.4 (page imprimée 7) et §2.16 (page imprimée 12) — `G:\Mon Drive\MyIA\IA\Bibliographie IA\MachineLearning\Deep Learning Foundations\2009 - Schmidhuber - Driven by Compression Progress (arXiv 0812.4360v2).pdf`.
- Horvitz et al., *Getting Serious about Humor* (ACL 2024), p. 856 (théorie de l'incongruité, renvois à Hutcheson 1750 et Morreall 2023) — `G:\Mon Drive\MyIA\IA\Bibliographie IA\MachineLearning\Computational Humor\2024 - Horvitz et al - Getting Serious about Humor.pdf`.
- Concerns du mainteneur : [#14458, 03/09/2026](https://github.com/jsboige/CoursIA/issues/14458#issuecomment-5525030620) et [#30657, 07/12/2026](https://github.com/jsboige/CoursIA/issues/30657#issuecomment-7496270312).
