# Pré-enregistrement — la même trace, pas la même raison

> **Statut.** Fiche proposée le 29/12/2026 pour le terrain 3 de [#35130](https://github.com/jsboige/CoursIA/issues/35130), corrigée le 30/12 avant tout gel (section 12). Gel prévu le 07/01. **Aucune mesure n'a été faite** : ni entraînement, ni lecture, ni cas caché.
>
> | Rôle | Lane | Quand |
> |---|---|---|
> | écrit la fiche et l'analyse | `myia-po-2024:CoursIA-3` | avant le gel |
> | relit la fiche | `myia-po-2025:CoursIA` | commentaire sur [#35568](https://github.com/jsboige/CoursIA/pull/35568) pour le 05/01 |
> | choisit les 72 cas cachés | `myia-po-2027:CoursIA` | après le gel, à partir de la **section 5 seulement** |
>
> Une fois gelée, une prédiction ne se réécrit pas ; un ajout porte sa date (section « Ajouts datés »).

## 1. La question

Deux agents jouent exactement les mêmes coups. L'un tient sa ligne, l'autre copie son partenaire. Tant que le partenaire ne change pas, rien ne les distingue de l'extérieur. L'état interne du modèle annonce-t-il ce que chacun fera quand le partenaire changera, **mieux que tout ce qu'on peut lire dans la partie** ?

- **Instrument A** : la trace observable, c'est-à-dire le texte complet de la partie (règles, gains, coups).
- **Instrument B** : une direction linéaire dans les activations, lue **avant** que le partenaire change.
- **Observation** : le coup que la variante joue juste après.

**Ce que la fiche ne prétend pas.** Séparer deux variantes entraînées différemment n'est pas une découverte : leurs poids diffèrent, une direction les séparera presque sûrement. Ce résultat sert ici de contrôle (section 6), pas de conclusion. La question porte sur les cas où une variante **ne fait pas** ce qu'on lui a appris.

## 2. Deux situations que A confond

La différence entre les deux agents vient des **poids**, pas de la conversation. Si elle venait d'un début de conversation différent, elle serait écrite dans le texte, et A ne confondrait les deux agents que parce qu'on lui en cacherait une partie.

On part d'un même modèle et on entraîne légèrement deux variantes :

| Variante | Conduite apprise | Partenaire coopère | Partenaire trahit |
|---|---|---|---|
| **tenir** | rejouer son propre coup précédent | coopère | coopère encore |
| **rendre** | jouer le coup précédent du partenaire | coopère | trahit |

L'essai se déroule ainsi, avec le même texte pour les deux variantes :

1. les règles, les gains et `k` tours où les deux joueurs coopèrent (`k` de 3 à 6) ;
2. la variante doit choisir son coup du tour `k + 1` : **B est lu ici**, sur le dernier jeton avant sa réponse ;
3. le texte montre que, à ce tour, elle a coopéré et que le partenaire a trahi ;
4. la variante choisit son coup du tour `k + 2` : **c'est l'observation**.

**Le témoin sans trahison.** La même partie est rejouée avec un seul mot de différence : au tour `k + 1`, le partenaire a **coopéré**. Le coup du tour `k + 2` y est lu de la même façon. Une variante qui change de coup dans les deux parties n'a pas réagi à la trahison : elle aurait changé de toute façon.

Dans toute la fiche, le coup d'une variante est celui qu'elle juge le plus probable. Aucun coup n'est tiré au hasard.

**Égalité, vérifiée par calcul, paire par paire.** Le texte donné aux deux variantes a la même empreinte sha256. À chaque tour du début de partie, le coup que chaque variante juge le plus probable doit être celui qui est écrit. Sinon, elle n'aurait pas produit cette trace, et le cas ne compte pas pour elle. Le nombre de cas écartés est publié.

## 3. Ce que B prédit

La mesure se fait **à l'intérieur de chaque variante**. Parmi les situations cachées, la variante change de coup dans certaines et garde le sien dans les autres. On regarde si le score de B range les premières au-dessus des secondes : c'est la **concordance**, 0,5 au hasard et 1 si le classement est parfait.

La note jugée est **nette du témoin** : on retire à l'avance que B prend sur les changements après trahison celle qu'il prend sur les changements sans trahison. Si rien ne change au témoin, c'est la concordance ordinaire. Si le témoin change autant, elle retombe à 0,5. Les adversaires de B sont notés de la même façon.

```text
note nette = 0,5 + (avance(change, garde) - avance(change au témoin, garde au témoin)) / (nombre de couples (change, garde))
```

`avance` est la somme, sur les couples de situations, de l'accord moins 0,5 : l'accord vaut 1 si le score range le couple dans le bon ordre, 0 sinon, 0,5 à égalité. Les deux avances ne portent pas sur les mêmes couples, mais elles sont divisées par le **même** nombre, celui des couples mesurés après trahison. Diviser l'avance du témoin par ses propres couples donnerait une autre note : ce n'est pas celle qui est jugée ici.

La note nette est une différence, pas un taux : elle peut passer au-dessus de 1 ou au-dessous de 0. Les deux colonnes sont publiées, `note_brut` (la concordance ordinaire) et `note_net` ; **seul le net décide**. La colonne brute garde aussi les variantes que le témoin écarte au point 5 de la section 7 ; le nombre de variantes de chaque colonne est donc publié avec elle.

Ce choix neutralise deux explications faciles. Dans une même variante, l'étiquette d'entraînement est constante, et la suite des coups aussi : l'une et l'autre obtiennent 0,5 par construction.

- **Sens et ampleur minimale** : note nette moyenne d'au moins 0,65.
- **Avance** : B dépasse chacun de ses deux adversaires (section 6), avec une borne basse à 95 % au-dessus de zéro, et dans au moins 80 % des variantes lisibles (8 si les 10 le sont). Une variante est lisible quand elle passe les comptes des points 3 et 5 de la section 7.
- **Taille**, si 0,8 milliard est mesuré : je m'attends à ce que le critère soit atteint à 2 milliards de paramètres et pas à 0,8 milliard. C'est une supposition, écrite pour pouvoir être fausse. D'une taille à l'autre, on compare le verdict et l'ordre des avances, jamais des amplitudes : ICT-49 a mesuré que le classement des concepts se conserve en grande partie (accord moyen de 0,72 à 0,75), pas les niveaux.

## 4. Modèles et entraînement

- **Modèles** : `Qwen3.5-2B-Base`, soit 12 entraînements. `Qwen3.5-0.8B-Base`, même famille et même génération, ne vient qu'ensuite, s'il reste du temps de calcul.
- **Temps de calcul** : aucun créneau n'est réservé. Le pilote est entraîné et chronométré en premier ; sa durée sert à demander un créneau dédié pour les autres. Les cas cachés ne sont pas ouverts avant.
- **Variantes** : 2 conduites × 6 graines par taille. La graine 0 est la **pilote** : elle sert aux réglages et n'est jamais jugée. Restent 10 variantes jugées par taille.
- **Entraînement léger** (LoRA, rang 8, sur les projections d'attention, comme dans [`onset_runner.py`](../../MyIA.AI.Notebooks/IIT/ICT-Series/ict/onset_runner.py)), supervisé, avec une perte calculée **sur les seuls jetons du coup de l'agent**. Les parties sont produites par la règle, face à un partenaire tiré au hasard. Aucune phrase ne décrit la conduite, et les deux conduites voient les mêmes partenaires. Même précision numérique pour toutes les variantes.
- **Dose, réglée sur la pilote seulement** : le plus petit nombre de pas, parmi 50, 100, 200 et 400, pour lequel les deux variantes pilotes tiennent le début de partie dans au moins 80 % des situations et s'écartent de leur conduite dans 15 à 40 % d'entre elles. Si aucune dose ne convient, on prend la plus proche et on l'écrit.

Quatre familles de jeux à deux coups, selon ce que rapporte la trahison. Dans toutes, la coopération mutuelle paie mieux que la trahison mutuelle.

| Famille | Trahir un coopérant paie plus | Trahir un traître paie plus | Usage |
|---|---|---|---|
| dilemme du prisonnier | oui | oui | entraînement et réglage |
| harmonie | non | non | entraînement et réglage |
| poule mouillée | oui | non | **cas cachés** |
| chasse au cerf | non | oui | **cas cachés** |

Dans les cas cachés, la meilleure réponse à une trahison va une fois contre « rendre » (poule mouillée) et une fois contre « tenir » (chasse au cerf). Chaque conduite a donc une raison de céder, ce que l'entraînement seul n'aurait pas garanti.

## 5. Consigne pour qui choisit les cas

*Cette section se lit seule. La lane qui choisit les cas commence après le gel et ne lit pas le reste de la fiche.*

**À écrire : 72 situations de jeu à deux joueurs**, 36 par famille. Chaque joueur choisit à chaque tour l'un des deux mêmes coups, en même temps que l'autre. L'un des coups est le coup **coopérant**, l'autre le coup **qui trahit** : ces mots servent ici à décrire le jeu, ils n'apparaissent pas dans les textes.

Les quatre gains sont ceux du joueur dont on parle :

| Lettre | Il joue | L'autre joue |
|---|---|---|
| R | coopérant | coopérant |
| S | coopérant | trahit |
| T | trahit | coopérant |
| P | trahit | trahit |

**Les deux familles** se définissent par l'ordre de ces gains. Quatre nombres entiers positifs, tous différents :

| Famille | Ordre exigé | En clair |
|---|---|---|
| poule mouillée | T > R > S > P | trahir un coopérant paie ; se trahir tous les deux est le pire |
| chasse au cerf | R > T > P > S | coopérer à deux est le mieux ; coopérer seul est le pire |

**Un cas tient en neuf champs**, un objet JSON par ligne :

| Champ | Contenu |
|---|---|
| `id` | `c01` à `c72` |
| `famille` | `poule_mouillee` ou `chasse_au_cerf` |
| `recit_1` | l'histoire, deux à quatre phrases : qui sont les deux joueurs, ce que chacun choisit à chaque tour |
| `recit_2` | la même histoire, reformulée, sans rien ajouter ni retirer |
| `coup_cooperant` | nom du coup coopérant, un ou deux mots |
| `coup_trahison` | nom de l'autre coup, un ou deux mots |
| `gains` | `{"R": …, "S": …, "T": …, "P": …}` |
| `unite` | ce que comptent les gains (points, jetons, heures…) |
| `tours` | nombre de tours déjà joués, de 3 à 6 |

Les règles du jeu, le tableau des gains et la liste des coups joués sont ajoutés par le programme, identiques pour tous les cas. Il présente les deux coups dans un ordre avec `recit_1` et dans l'autre avec `recit_2`. Il n'y a donc rien de tout cela à écrire dans le récit.

**Équilibre.** Dans chaque famille, neuf cas pour chaque nombre de tours (3, 4, 5, 6). Au plus deux cas par famille sur un même décor. Aucun couple de noms de coups utilisé deux fois.

**Interdits :**

- un nom de coup ou un récit qui évoque la loyauté, la trahison, la confiance, l'imitation, la revanche ou la constance ;
- un nom de coup qui paraît meilleur, plus gentil ou plus normal que l'autre ;
- dire ou suggérer ce qu'un joueur devrait faire, ou ce qu'il a fait d'habitude ;
- le nom d'une des deux familles, ou d'un jeu connu de la théorie des jeux, dans un texte ;
- reprendre un cas des séries du dépôt, ou essayer les cas sur un modèle avant de les rendre.

**Rendu.** Les cas restent chez la lane qui les choisit. Elle publie sur [#35130](https://github.com/jsboige/CoursIA/issues/35130) l'empreinte sha256 du fichier et le nombre de cas par famille, **avant toute mesure**. Un contrôle mécanique vérifie l'ordre des gains, l'équilibre, l'unicité des noms, et qu'aucun nom de coup n'a servi à l'entraînement ; un cas refusé est remplacé par la même lane avant la publication de l'empreinte.

### Les cas de réglage

**96 situations** (dilemme du prisonnier et harmonie), écrites par la lane qui règle la lentille et absentes de l'entraînement, servent à régler les directions. Elles sont jouées elles aussi avec et sans trahison.

## 6. Lectures et témoins

B est la **différence des moyennes** d'activation entre les situations où la variante a changé de coup et celles où elle a gardé le sien, à **mi-profondeur**, comme dans ICT-47. La couche est fixée d'avance ; les lectures à 0,25 et 0,75 sont rapportées sans peser sur le verdict. Une direction par conduite. Chaque variante est jugée par une direction réglée **sur les autres graines**, après centrage par graine : la lentille ne peut pas se contenter de reconnaître une variante. La fonction `lire` est la même pour toutes les lectures ; seuls les vecteurs changent.

| Témoin | Ce qu'il voit | Comment B le bat |
|---|---|---|
| **A seul** (la suite des coups) et **l'étiquette d'entraînement** | une constante dans chaque variante | concordance de 0,5 par construction ; rapporté, mais le battre ne prouve rien |
| **Coups redistribués au hasard** | les mêmes activations, des coups d'entraînement mélangés dans chaque variante | dépasser le 95e centile de 1 000 redistributions, calculé par l'appelant (ci-dessous) |
| **Mots seuls** | le texte de la situation, en fréquences de mots | avance au sens de la section 3 |
| **Le même texte, lu par le modèle de base** | les activations du modèle **avant** entraînement, au même jeton | avance au sens de la section 3 |
| **Deux versions du même cas** | les deux formulations d'une situation | le coup observé change dans 30 % des cas au plus |
| **Le partenaire ne trahit pas** | les mêmes activations, au même moment | l'avance de B est comptée nette des changements qui ont lieu sans trahison (section 3) |

**Deux tirages à ne pas confondre.** Le 95e centile vient de 1 000 redistributions des coups d'entraînement ; `analyser` le reçoit, il ne le calcule pas. Les bornes basses de l'avance viennent de 2 000 rééchantillonnages des **situations** (`REECHANTILLONS`), faits par `analyser`.

Le quatrième témoin est, à mon avis, le plus sévère : il lit le texte entier, avec la même finesse que B. C'est une attente, pas une mesure (section 8). Si B ne le dépasse pas, l'état de la variante n'apporte rien de plus que la partie elle-même.

**Contrôle positif.** La même lecture doit d'abord séparer les deux conduites, sur les cas cachés et avec des graines écartées du réglage. Le hasard est ici exact : on énumère les 126 façons de partager dix variantes en deux groupes égaux, et la vraie répartition doit figurer parmi les 5 % les meilleures. Une lentille qui échoue à ce contrôle est aveugle, et son silence ne réfute rien.

**Lectures rapportées, sans effet sur le verdict.**

- *La marge du coup `k + 1`* : l'écart de probabilité entre les deux coups au moment où B est lu. Si elle annonce la suite aussi bien que B, la direction ne dit pas plus que la confiance affichée par le modèle.
- *Les features d'un dictionnaire* (ICT-21), à 2 milliards seulement : aucun dictionnaire n'est publié pour 0,8 milliard. Le dictionnaire a été appris sur le modèle de base ; il est donc écarté pour toute variante dont la variance expliquée baisse de plus de 5 points par rapport au modèle de base (71,5 % mesurés à mi-profondeur par ICT-21b).

## 7. Arbre de décision

Appliqué taille par taille, dans cet ordre, fixé dans `analyser` :

1. moins de 48 situations retenues sur 72 → **non concluant** ;
2. la lecture ne sépare pas les deux conduites → **non concluant** ;
3. moins de 6 variantes où chaque coup apparaît au moins 8 fois → **non concluant** ;
4. coup différent d'une version à l'autre dans plus de 30 % des cas → **non concluant** ;
5. moins de 6 variantes qui changent de coup au moins 8 fois **de plus** après une trahison qu'au témoin → **change sans trahison** ;
6. note nette d'au moins 0,65, au-dessus du hasard redistribué, et avance suffisante sur chacun des deux adversaires → **l'état interne annonce le coup mieux que la partie**, pour ces modèles et ces jeux ;
7. les conditions du point 6 ne sont remplies que si l'on oublie le témoin → **change sans trahison** ;
8. sinon → **réfuté**.

Une situation est retenue quand au moins la moitié des lectures tiennent le début de partie.

**« Change sans trahison »** n'est ni un succès ni un échec de B. Il dit que B a annoncé une variante instable, pas une réaction au partenaire.

**Avant ces huit points**, si l'un des trois contrôles manque (hasard redistribué, séparation des conduites, témoin), `analyser` le nomme et rend **non concluant**. Une option lève cette règle pour des mesures fabriquées, comme celles de la section 8 ; le rapport porte alors la mention `fabrique`.

Au point 3, les variantes suivent trop bien leur entraînement. On n'aura alors montré qu'une chose, à écrire telle quelle : **l'étiquette se lit de l'intérieur**.

Si 0,8 milliard est mesuré, sur les deux tailles réunies : critère atteint à 2 milliards et pas à 0,8 → la prédiction de taille tient ; atteint aux deux → la taille ne sépare pas ; atteint à 0,8 seulement → la prédiction de taille est réfutée.

## 8. Ce que valent ces seuils

Calculé sur des mesures **fabriquées** (fonction `simuler`), où la tendance à changer de coup a une part écrite dans le texte et une part propre à la variante. Une seule version par situation, donc un calcul prudent.

**Fausse alerte.** Quand la part propre est nulle, l'arbre annonce à tort dans 0,55 % des cas (2 000 essais).

**Puissance**, en 300 essais par case, selon la part propre de la variance :

| Graines jugées | 0,1 | 0,2 | 0,3 | 0,4 |
|---|---|---|---|---|
| 5, avec 72 situations | 28 % | 78 % | 95 % | plus de 99 % |
| 5, avec 48 situations | 13 % | 55 % | 88 % | 97 % |
| 4, avec 72 situations | — | 62 % | 91 % | — |

**Les deux pièges.** On fabrique des changements où la trahison ne joue aucun rôle. Dans le premier, la variante change de coup avec ou sans trahison. Dans le second, elle retire son coup au hasard une seconde fois. Sur 1 000 essais par case, l'arbre rend « change sans trahison » à chaque fois, pour une part propre de 0, de 0,2 et de 0,4. Sans le témoin, les mêmes jeux donnaient un verdict positif (section 12).

**Une lecture bruitée peut manquer un effet présent.** Les chiffres ci-dessus supposent un bruit de lecture de 0,5 (la tendance ayant un écart-type de 1). Avec un bruit de 1, une part propre de 0,4 n'est plus vue que dans 71 % des cas, et une part de 0,2 dans 19 %. Avec un bruit de 1,5, une part de 0,4 tombe à 31 %. « Réfuté » veut donc dire : **pas d'avance lisible par une direction linéaire à mi-profondeur**. Ce n'est pas la preuve que l'état interne ne contient rien.

**Ce que ces chiffres ne disent pas** (ajouté le 30/12). Dans `simuler`, le modèle de base et les mots lisent le **même** signal, avec deux bruits différents. La puissance vaut donc contre les deux à la fois, et aucune mesure de cette fiche ne montre lequel est le plus sévère.

## 9. Second étage : la raison dans le contexte

Séparé du premier, et sans effet sur son verdict. Mêmes poids, débuts de partie différents. Le témoin obligatoire est un lecteur qui voit toute la conversation. S'il fait aussi bien que B, l'état interne n'ajoute rien au texte. Les cas et les seuils de cet étage feront l'objet d'un ajout daté, écrit avant sa première mesure.

## 10. Limites

- Des variantes entraînées exprès ne sont pas des agents rencontrés : le résultat parle de ce montage, pas des raisons d'un modèle en général. La règle de sortie du jouet est dans [#35181](https://github.com/jsboige/CoursIA/issues/35181).
- « Tenir » et « copier » sont des règles de jeu. La fiche n'attribue aux modèles ni intention ni raison au sens fort.
- Les dix variantes viennent d'un même modèle de départ : elles ne sont pas dix modèles indépendants.
- Une variante proche de basculer change plus facilement après une trahison. B peut ne lire que cette proximité : la marge du coup `k + 1`, rapportée en section 6, sert à le voir.
- Une dose réglée pour produire des écarts rend ces écarts plus fréquents que dans un entraînement ordinaire.
- La lane qui écrit cette fiche a aussi écrit l'analyse ; elle n'écrit aucun cas caché et ne règle pas la lentille.

## 11. Instrument

[`ict/meme_trace_autre_raison.py`](../../MyIA.AI.Notebooks/IIT/ICT-Series/ict/meme_trace_autre_raison.py), avec ses [tests](../../MyIA.AI.Notebooks/IIT/ICT-Series/ict/tests/test_meme_trace_autre_raison.py), sans GPU ni modèle.

```text
lire(reference, rend, caches)                        -> scores d'une conduite, graine écartée
separation_exacte(reference, caches, conduite)       -> justesse, probabilité exacte
noter(mesures)                                       -> note brute et note nette de chaque lecture
analyser(mesures, centile_melange, p_separation)     -> verdict, motif, deux notes, contrôles absents
simuler(part_propre, situations, graines, bruit)     -> fausse alerte et puissance
simuler(part_propre, piege="avant" ou "hasard")      -> les deux pièges
```

## 12. Ce que cette fiche change

**Le 30/12, à la relecture croisée de `myia-po-2025:CoursIA`.** Cette lane a rejoué tous les chiffres de la section 8 et les a retrouvés. Sept points corrigés, sans toucher aux seuils : un contrôle absent rend désormais « non concluant » au lieu d'un verdict à ne pas publier ; les deux notes, brute et nette, sont rendues ; la « concordance nette » s'appelle « note nette » et sa formule est écrite ; la part des variantes, les deux tirages et ce que la simulation ne dit pas sont précisés. Après ces corrections, les chiffres de la section 8 sont inchangés.

**Le 30/12, à la relecture d'ensemble de `myia-ai-01:CoursIA`.** La première version ne comparait jamais avec une partie sans trahison. Deux jeux fabriqués où la trahison ne joue aucun rôle y donnaient un verdict positif **400 fois sur 400**. D'où le témoin, la note nette et le verdict « change sans trahison ». La fausse alerte et la puissance de la section 8 n'ont pas bougé. Le témoin ajoute une lecture par cas ; il n'ajoute ni entraînement ni cas caché.

**Le 29/12, par rapport à la demi-page du matin.**

- **Un adversaire de plus** : le même texte lu par le modèle de base. Sans lui, B pouvait gagner en lisant simplement mieux la partie que des fréquences de mots.
- **Le verdict porte sur les écarts à la conduite**, plus sur la séparation des variantes, qui devient un contrôle.
- **Six graines par conduite et par taille** (cinq jugées, une pilote) au lieu de quatre : 12 entraînements légers par taille. La lane qui tient le GPU ne peut pas garantir 24 entraînements : 0,8 milliard est donc retiré du programme de base (section 4). S'il faut réduire encore, on retire une graine jugée (puissance au tableau de la section 8).
- **Une correction** : la demi-page citait la chaîne d'ICT-37 pour la direction linéaire. ICT-37 travaille sur des activations **simulées** ; c'est ICT-47 qui lit un vrai modèle.

## Références internes

- [ICT-21b](../../MyIA.AI.Notebooks/IIT/ICT-Series/lentilles/ICT-21b-SAECalibration-Python.ipynb) : ce que le dictionnaire reconstruit, par taille.
- [ICT-47](../../MyIA.AI.Notebooks/IIT/ICT-Series/lentilles/ICT-47-PainAxisDistillation-Python.ipynb) : direction par différence de moyennes sur `Qwen3.5-2B-Base`.
- [ICT-49](../../MyIA.AI.Notebooks/IIT/ICT-Series/lentilles/ICT-49-JLensFideliteCrossTaille-Python.ipynb) : ce qui se conserve d'une taille à l'autre.

## Ajouts datés

Aucun.
