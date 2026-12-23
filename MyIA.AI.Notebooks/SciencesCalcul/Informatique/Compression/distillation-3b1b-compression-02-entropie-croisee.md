# 3Blue1Brown, « Cross-entropy: Compression ratios as loss functions » — distillation de la partie 2

> **Statut.** Document de distillation, grade **C-documentaire**. Il ne contient aucun calcul neuf : il relit une vidéo, en extrait une table de passages horodatés et dit ce que chaque passage ajoute aux carnets de la série. See [#29608](https://github.com/jsboige/CoursIA/issues/29608) (feuille), [#29605](https://github.com/jsboige/CoursIA/issues/29605) (Epic, pli P1).
>
> **Source.** Partie 2 de la trilogie « Compression is Intelligence », 3Blue1Brown, 16 juillet 2026, 33 min 51 s : <https://www.youtube.com/watch?v=GlYgs6v2YfU>. Les citations sont relevées sur les **sous-titres anglais manuels** de la vidéo (relevé du 1er décembre 2026, conversion en texte horodaté, une ligne par sous-titre). Elles sont **vérifiées contre ce sous-titre**, pas contre l'audio : la ponctuation et le découpage sont ceux de l'auteur des sous-titres.

## Ce que la vidéo établit, dans son ordre

La partie 1 construisait l'entropie comme le nom d'un calcul de compression déjà fait. La partie 2 reprend le même code et change la loi : le code reste celui de l'ancienne distribution, et la vidéo mesure ce que coûte cet écart. La cross-entropy sort de ce coût avant d'être nommée, puis la seconde moitié la retrouve par un chemin entièrement différent — une perte d'apprentissage — et montre que les deux chemins se rejoignent.

| Temps | Citation courte | Idée | Interprétation | Limite |
|---|---|---|---|---|
| 0:00 | « a kind of wild paper from 2002 called Language Trees and Zipping » | Clustering de documents par langue, puis arbre de parenté, sans aucune connaissance linguistique préalable (0:24–0:32). | C'est l'exemple d'ouverture qui annonce la cross-entropy (1:54). | L'article est de 2001 sur arXiv et publié en 2002 ; vérifié sur copie archivée, voir ci-dessous. |
| 0:50 | « append a small snippet of B to the end of A, and compress the result » | Comparer la taille du fichier `A + b` à celle de `A` seul (0:56). | Différence de longueurs = coût du fragment de B sous un code optimisé pour A. | Recette **simplifiée** : la métrique réellement définie est plus compliquée, l'auteur le dit lui-même (13:46). |
| 1:19 | « a specific metric for how far away two documents are » | La distance est fondée exclusivement sur la co-compression. | C'est une mesure de *remoteness*, pas une distance métrique au sens strict. | — |
| 1:31 | « was enough to recover the tree of language lineage » | L'arbre de parenté tombe de cette distance. | L'article construit un arbre **non enraciné**, sans hypothèse d'ancêtre commun (vérifié ci-dessous). | La vidéo dit « tree of shared lineage » (0:24), plus fort que l'article. |
| 1:54 | « the specific concept underlying this example is something known as cross-entropy » | Le concept sous-jacent à l'exemple gzip. | C'est la première annonce du sujet de la vidéo. | — |
| 3:02 | « It's easiest to motivate cross-entropy in the context of encoding messages into sequences of bits » | Retour au robot de la partie 1 : quatre instructions, 1/2, 1/4, 1/8, 1/8 (3:48–3:53). | Le cas jouet est réutilisé pour un second usage. | — |
| 4:22 | « for an optimal code, the number of bits that you allocate to a given symbol looks like the negative log base 2 of the probability » | Le fait général dont le code du robot est un cas. | C'est le résultat de la partie 1, énoncé ici comme acquis. | Exact pour un code optimal symbole par symbole. |
| 5:20 | « imagine your space agency has decided to change the plan » | **Seconde distribution** : 1/8, 1/8, 1/4, 1/2. | La loi change, le code ne change pas. | — |
| 5:38 | « Supposing all of your encoding and decoding systems are hard-coded to use the previous encoding scheme » | Le code reste celui optimisé pour l'ancienne loi. | Condition du calcul : c'est l'écart entre code et réalité qui est mesuré. | — |
| 6:07 | « an average of 2.625 bits per message » | Somme pondérée : 1/8 fois 1 bit, 1/8 fois 2 bits, 3/4 fois 3 bits. | **C'est la cross-entropy** de l'ancienne distribution évaluée sous la nouvelle loi. | Le nombre dépend du code choisi, pas seulement des deux lois. |
| 6:13 | « the cross entropy of the original distribution relative to the new one » | Nom de la quantité calculée. | La distribution du code est celle de référence ; la distribution réelle fournit les poids. | — |
| 7:02 | « An encoding optimized for this first distribution, Q, allocates negative log base 2 of Q sub i bits to each symbol » | Notations : P = nouvelle loi (poids), Q = loi du code (hauteurs). | Convention de la vidéo, pas une convention universelle. | « The specific notation that you'll see out in the wild is a little bit of a mess » (8:08). |
| 7:59 | « this general expression is, by definition, the cross entropy of the distribution Q relative to the distribution P » | Formule générale H(P, Q). | La définition est posée, pas démontrée. | — |
| 8:19 | « the width of each bar is P sub i, while the height is the negative log base 2 of Q sub i » | Lecture graphique : largeur = poids, hauteur = coût du code. | Rend visible que les deux distributions jouent des rôles différents. | — |
| 9:02 | « because each symbol has the same amount of information, one bit, the weights in the weighted sum don't actually make any difference » | Cas symétrique : Q uniforme contre P = 90/10 ; cross-entropy = 1 bit = H(Q). | Contre-exemple utile : la cross-entropy n'est pas toujours supérieure à l'entropie du code. | — |
| 9:59 | « that weighted sum is around 1.74 bits » | Cas inversé : Q = 90/10, P uniforme. | Le même couple de lois, dans l'autre sens, coûte 1,74 bit. | Arrondi de l'auteur ; pas de valeur exacte donnée. |
| 10:10 | « notice how much order matters here » | L'échange des rôles change la valeur. | C'est l'asymétrie, énoncée ici comme un fait calculé. | — |
| 11:02 | « the value where it achieves that minimum is the one where P and Q are identical » | À P fixé, la cross-entropy est minimale en Q = P. | Propriété centrale de la vidéo. | Établie sur un graphique à deux issues, puis affirmée en général (12:08). |
| 11:38 | « That traced out shape is a new curve » | La courbe des minima, en vert, est l'entropie de P (12:02). | « The smallest value is the entropy of P » (12:21). | — |
| 12:59 | « how that opening example of zipping and language trees is basically an application of cross entropy » | Le zipper est un code optimisé pour A, appliqué à B. | Le pont entre l'ouverture et la théorie est posé explicitement. | — |
| 13:56 | « this is not exactly cross entropy for a number of reasons » | Deux raisons : (1) on compare des **échantillons**, pas des distributions ; (2) gzip « is not perfect compression achieving the Shannon limit. Very far from it » (14:13–14:19). | La distance gzip est une **estimation empirique** de cross-entropy, pas la quantité elle-même. | C'est la limite que doit porter tout exercice fondé sur gzip. |
| 15:36 | « Modern language models divide text into tokens » | Un modèle est une fonction d'une suite de tokens vers une distribution sur le token suivant. | Cadre minimal de la seconde moitié. | — |
| 17:28 | « you measure the average information per token from the model's perspective » | La perte est la moyenne de −log p(token vrai). | « That's really all there is to pre-training » (19:45). | Batching, optimiseurs et échelle sont explicitement laissés de côté (20:10–20:17). |
| 19:21 | « you almost always use the natural log instead of a log base 2 » | Facteur constant absorbé par le taux d'apprentissage. | Les carnets en bits et la pratique en nats diffèrent d'une constante. | — |
| 20:42 | « people call it cross-entropy loss » | Alors que la formule de cross-entropy n'apparaît nulle part dans l'explication directe. | La première justification donnée (« a fully skewed distribution » sur le token vrai, 20:57) est jugée « very lame » par l'auteur (21:22). | — |
| 22:25 | « whatever choice we make, we're going to label it as F » | Exemple « My name is ___ » : beaucoup d'instances, donc une moyenne pondérée par les fréquences réelles P (23:34). | Si F = −log Q, la perte moyenne **est** la cross-entropy du modèle relativement aux statistiques des données (24:00). | — |
| 24:30 | « this implication goes the other way around » | Si l'on exige que la perte moyenne soit minimale **seulement** quand le modèle reproduit les statistiques, F doit être un logarithme. | Argument par multiplicateur de Lagrange ; la dérivée de F doit valoir une constante sur q, « and only logarithms have that property » (25:36). | L'auteur renvoie les détails à l'écran et les juge secondaires (25:42). |
| 26:30 | « It's something called distillation » | La perte est la cross-entropy de la distribution du petit modèle relativement à celle du grand (27:21). | Plus riche que le pré-entraînement, qui ne donne du poids qu'au seul token vrai (27:31). | — |
| 27:39 | « it's the difference between trying to learn chess just by watching a game versus having someone better than you talk through all the possible good moves » | Analogie de la distillation. | Explique le gain d'information par exemple, « just on a single example » (28:02). | Analogie, pas une mesure. |
| 29:21 | « to turn a general predictor into a compressor » | Annonce de la partie 3 : les bits utilisés par le code approchent l'information du texte du point de vue du modèle. | « It's actually very surprising this is even possible » (29:42) ; la perte de cross-entropy devient « equivalent to training the model to be the best possible text compressor » (29:51). | Promesse, non montrée ici. |
| 31:35 | « what is KL divergence? » | C'est la différence entre cross-entropy et entropie : « how many bits per symbol are you wasting by using a poorly optimized code » (32:02). | Sur le cas du robot, c'est la différence entre les bits du code non optimisé et ceux du code optimisé (32:10). | — |
| 32:33 | « it's not exactly a difference though, because it's asymmetric » | Nulle quand les lois coïncident, croissante quand elles s'écartent, mais pas symétrique. | Ce n'est pas une métrique. | — |
| 33:11 | « what would happen if instead you used the KL divergence? » | Troisième question laissée au spectateur : distiller avec KL plutôt qu'avec la cross-entropy. | Question ouverte, sans réponse dans la vidéo. | — |

## Ce qui est mesuré, cité, ouvert

- **Mesuré dans cette page** : rien. Aucun code n'est exécuté ; les passages sont relevés sur le sous-titre manuel.
- **Cité, et lu sur la copie archivée** : Benedetto, Caglioti et Loreto, *Language Trees and Zipping* (détail ci-dessous).
- **Cité depuis la vidéo seule** : le 2,625 bits du robot (6:07) et le 1,74 bit (9:05) sont des calculs faits à l'écran, non reproduits ici ; la propriété « minimum atteint en Q = P, valeur H(P) » est affirmée après un graphique à deux issues ; l'argument de Lagrange n'est pas écrit dans les sous-titres.
- **Ouvert** : la démonstration de la propriété du minimum en dimension quelconque (la vidéo ne donne que le cas à deux issues et une image) ; la question finale sur la distillation par KL ; l'articulation avec le carnet de codage arithmétique (pli P2).

## Vérification de l'article de 2002 (copie archivée)

L'article n'était pas au gisement. Il a été récupéré depuis arXiv, archivé dans le gisement partagé `Bibliographie IA/InformationTheory/` sous le nom `2002 - Benedetto Caglioti Loreto - Language Trees and Zipping (PhysRevLett 88 048702, arXiv cond-mat_0108530v2).pdf`, puis lu avant d'être cité.

**Identité.** *Language Trees and Zipping*, Dario Benedetto, Emanuele Caglioti et Vittorio Loreto, arXiv `cond-mat/0108530v2` (déposé le 31 août 2001, révisé le 19 décembre 2001), publié dans *Physical Review Letters* 88, 048702 (2002), DOI `10.1103/PhysRevLett.88.048702`. La vidéo dit « a paper from 2002 » : c'est la date de publication, pas celle du dépôt.

**Ce que l'article définit réellement.** Pour deux textes A et B et un fragment b de B, la longueur du fragment sous le code de A est `ΔAb = L(A+b) − L(A)`. L'estimation de l'entropie relative par caractère est

> `SAB = (ΔAb − ΔBb) / |b|` (équation 1),

où `ΔBb / |b|` estime l'entropie de la source B. Pour la matrice de distances servant à l'arbre, l'article symétrise et normalise autrement :

> `SAB = (ΔAb − ΔBb) / ΔBb + (ΔBa − ΔAa) / ΔAa` (équation 2),

puis rend la matrice conforme à l'inégalité triangulaire, « since the relative entropy is not a distance in the mathematical sense ». L'arbre est construit par la méthode de Fitch-Margoliash du paquet PhylIP.

**Écarts entre la vidéo et l'article, et leur portée.**

- La recette de 0:50 (« comparer la taille de A+b à celle de A ») donne `ΔAb` seul. L'équation 1 retranche `ΔBb` : c'est la différence entre le coût du fragment sous le code de A et son coût sous le code de B. La vidéo reconnaît la simplification (13:46 : « the specific distance metric that the authors defined was a little more complicated than this »). Un carnet qui reprendrait la recette simplifiée comme si c'était l'article se tromperait de formule.
- Le vocabulaire de la parenté est plus prudent dans l'article : l'arbre est **non enraciné**, « it does not require any hypothesis about common ancestors for the languages », et « the branch lengths do not correspond to the actual distances in the distance matrix ». La vidéo parle de « tree of shared lineage » (0:24) ; l'article parle de positions relatives.
- L'article ne revendique pas l'antériorité : il renvoie à Li et Vitányi pour « a rigorous definition of distance between two bodies of knowledge ».

**Résultats annoncés par l'article.** Reconnaissance de la langue sur 100 textes dans les 10 langues officielles de l'Union européenne, correcte pour chaque texte, et dès 20 caractères ; attribution d'auteur sur 90 textes, 93,3 % de réussite au premier rang ; arbre construit sur plus de 50 versions de la Déclaration universelle des droits de l'homme, où « essentially all the main linguistic groups » sont retrouvés (roman, celtique, germanique, ougro-finnois, slave, balte, altaïque), avec le maltais et le basque isolés.

## Mise en regard des carnets de la série

| Carnet | Ce qu'il contient déjà | Ce que la vidéo ajoute | Décision |
|---|---|---|---|
| [DL-00-Theorie-Information-Python](../../../ML/DataScienceWithAgents/03-Deep-Learning/DL-00-Theorie-Information-Python.ipynb) et son [jumeau C#](../../../ML/DataScienceWithAgents/03-Deep-Learning/DL-00-Theorie-Information-CSharp.ipynb) | Section 2 : la cross-entropy est « le coût idéal d'un code ajusté à q, évalué sur des tirages de p », et l'identité H(p,q) = H(p) + D_KL. | Le **chiffre** de ce coût (2,625 bits sur le robot de la partie 1) et l'argument qui force le logarithme dans une perte d'apprentissage. | **Renvoi livré** : une phrase en fin de section 2, dans les deux jumeaux. |
| [02_NGrammes_Modeles_De_Langue](../../../NLP/02_NGrammes_Modeles_De_Langue.ipynb) et son [jumeau C#](../../../NLP/02_NGrammes_Modeles_De_Langue-CSharp.ipynb) | La perplexité est définie comme l'exponentielle de la moyenne des log-pertes ; cas du zéro et du test vide traités. | Le lien explicite avec la cross-entropy par token, et le fait qu'un compresseur généraliste ne fournit qu'une **estimation grossière** de cette référence. | **Renvoi livré** : une phrase dans « Que mesure la perplexité ? », dans les deux jumeaux. |
| [Texte-22-Evaluating_Generated_Text-Python](../../../GenAI/Texte/Texte-22-Evaluating_Generated_Text-Python.ipynb), section 3 | PPL = exp(cross-entropy moyenne) est déjà écrit, avec la traduction « val loss 2,1 → perplexité 8,2 ». | **Pourquoi** le logarithme plutôt qu'une autre fonction décroissante, et le lien avec la distillation. | **Renvoi livré** : une phrase en fin de section 3. |
| [Compression-03](Compression-03-LZ77-Python.ipynb) | LZ77 et les pointeurs vers les occurrences antérieures. | La lecture de gzip comme code « very far from » la limite de Shannon (14:13), et son usage comme distance entre textes. | **Rien à ajouter dans le carnet.** Ce constat est une limite à porter dans l'exercice de distance de compression, pas un contenu de plus sur LZ77. |

## Un exercice de distance de compression, sans nouveau carnet

Le pli P3 de l'Epic (#29605) demande un exercice qui éprouve la distance entre textes. La matière est ici, et les bornes aussi :

- **Principe.** Sur deux textes de langues différentes, calculer `ΔAb` pour un fragment de B, puis `ΔBb`, et en déduire l'équation 1 de l'article. Classer ensuite un texte inconnu en choisissant le texte de référence de `Δ` minimal, comme le fait l'article pour la reconnaissance de langue.
- **Témoin négatif obligatoire.** Deux textes de la **même** langue doivent produire une distance plus faible que deux textes de langues différentes ; sinon, l'exercice mesure le hasard.
- **Ce qui doit rester dit dans l'énoncé.** gzip n'atteint pas la limite de Shannon (vidéo, 14:13) : la valeur obtenue est une estimation, pas la cross-entropy. Et la distance calculée ainsi ne satisfait pas l'inégalité triangulaire sans la normalisation de l'équation 2.
- **Où il irait.** Le carnet [Compression-03](Compression-03-LZ77-Python.ipynb) possède LZ77 et le zipper ; l'exercice s'y ajouterait sans nouveau carnet. Il reste **à écrire**, et n'est pas livré par cette page.

## Ce que cette page prépare

- **Pli P2** (codage arithmétique) : la promesse de 29:21 — transformer un prédicteur en compresseur, avec des bits qui approchent l'information du texte du point de vue du modèle — est l'objectif de mesure de la partie 3.
- **Pli P3** (prédire, c'est compresser) : l'exercice de distance de compression ci-dessus, et la phrase de 29:51 qui rend la perte de cross-entropy équivalente à l'entraînement du meilleur compresseur de texte.
- **Partie 3** : distillation de la partie 3 (codage arithmétique), tranche suivante de la feuille.

## Transcripts

Les quatre transcripts horodatés (parties 1 à 3, conférence de Sutskever) sont conservés hors dépôt, avec leur provenance, dans le gisement partagé : `Bibliographie-travaux/2026-12-01-transcripts-3b1b-compression/`. Aucun transcript intégral n'entre dans le dépôt.
