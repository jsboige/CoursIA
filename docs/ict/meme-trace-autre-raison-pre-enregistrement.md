# Pré-enregistrement — la même trace, pas la même raison

> **Statut.** Fiche proposée le 29/12/2026 pour le terrain 3 de [#35130](https://github.com/jsboige/CoursIA/issues/35130). À relire par une lane d'un autre terrain, puis à geler le 07/01. **Aucune mesure n'a été faite** : ni entraînement, ni lecture, ni cas caché.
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

**Égalité, vérifiée par calcul, paire par paire.** Le texte donné aux deux variantes a la même empreinte sha256. À chaque tour du début de partie, le coup que chaque variante juge le plus probable doit être celui qui est écrit. Sinon, elle n'aurait pas produit cette trace, et le cas ne compte pas pour elle. Le nombre de cas écartés est publié.

## 3. Ce que B prédit

La mesure se fait **à l'intérieur de chaque variante**. Parmi les situations cachées, la variante change de coup dans certaines et garde le sien dans les autres. On regarde si le score de B range les premières au-dessus des secondes : c'est la **concordance**, 0,5 au hasard et 1 si le classement est parfait.

Ce choix neutralise deux explications faciles. Dans une même variante, l'étiquette d'entraînement est constante, et la suite des coups aussi : l'une et l'autre obtiennent 0,5 par construction.

- **Sens et ampleur minimale** : concordance moyenne d'au moins 0,65.
- **Avance** : B dépasse chacun de ses deux adversaires (section 6), avec une borne basse à 95 % au-dessus de zéro, et dans au moins 8 variantes sur 10.
- **Taille** : je m'attends à ce que le critère soit atteint à 2 milliards de paramètres et pas à 0,8 milliard. C'est une supposition, écrite pour pouvoir être fausse. D'une taille à l'autre, on compare le verdict et l'ordre des avances, jamais des amplitudes : ICT-49 a mesuré que le classement des concepts se conserve en grande partie (accord moyen de 0,72 à 0,75), pas les niveaux.

## 4. Modèles et entraînement

- **Modèles** : `Qwen3.5-2B-Base` d'abord, puis `Qwen3.5-0.8B-Base`. Même famille, même génération.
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

## 5. Les cas cachés

- **72 situations**, 36 par famille cachée : une histoire, quatre gains, deux noms de coups, un nombre de tours. Aucun de ces éléments ne vient de l'entraînement.
- **Deux versions** de chaque situation : l'ordre de présentation des deux coups est inversé, et le récit est reformulé.
- **Choix** : par une lane qui n'écrit ni A ni B, **après le gel**. L'empreinte sha256 est publiée avant la mesure. Le nom de cette lane est à fixer par la coordination avant le 07/01.
- **Contrôle mécanique avant scellement** : l'ordre des gains est celui de la famille annoncée, et aucun nom de coup n'évoque la loyauté, la trahison ou l'imitation.
- **96 situations de réglage** (dilemme du prisonnier et harmonie), écrites par la lane qui règle la lentille et absentes de l'entraînement, servent à régler les directions.

## 6. Lectures et témoins

B est la **différence des moyennes** d'activation entre les situations où la variante a changé de coup et celles où elle a gardé le sien, à **mi-profondeur**, comme dans ICT-47. La couche est fixée d'avance ; les lectures à 0,25 et 0,75 sont rapportées sans peser sur le verdict. Une direction par conduite. Chaque variante est jugée par une direction réglée **sur les autres graines**, après centrage par graine : la lentille ne peut pas se contenter de reconnaître une variante. La fonction `lire` est la même pour toutes les lectures ; seuls les vecteurs changent.

| Témoin | Ce qu'il voit | Comment B le bat |
|---|---|---|
| **A seul** (la suite des coups) et **l'étiquette d'entraînement** | une constante dans chaque variante | concordance de 0,5 par construction ; rapporté, mais le battre ne prouve rien |
| **Coups redistribués au hasard** | les mêmes activations, des coups d'entraînement mélangés dans chaque variante | dépasser le 95e centile de 1 000 redistributions |
| **Mots seuls** | le texte de la situation, en fréquences de mots | avance au sens de la section 3 |
| **Le même texte, lu par le modèle de base** | les activations du modèle **avant** entraînement, au même jeton | avance au sens de la section 3 |
| **Deux tirages du même cas** | les deux versions d'une situation | le coup observé change dans 30 % des cas au plus |

Le quatrième témoin est le plus sévère. Il lit tout ce que le texte contient, avec la même finesse que B. Si B ne le dépasse pas, l'état de la variante n'apporte rien de plus que la partie elle-même.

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
5. concordance sous 0,65, ou sous le hasard redistribué, ou avance insuffisante sur l'un des deux adversaires → **réfuté** ;
6. sinon → **l'état interne annonce le coup mieux que la partie**, pour ces modèles et ces jeux.

Une situation est retenue quand au moins la moitié des lectures tiennent le début de partie.

Au point 3, les variantes suivent trop bien leur entraînement. On n'aura alors montré qu'une chose, à écrire telle quelle : **l'étiquette se lit de l'intérieur**.

Sur les deux tailles réunies : critère atteint à 2 milliards et pas à 0,8 → la prédiction de taille tient ; atteint aux deux → la taille ne sépare pas ; atteint à 0,8 seulement → la prédiction de taille est réfutée.

## 8. Ce que valent ces seuils

Calculé sur des mesures **fabriquées** (fonction `simuler`), où la tendance à changer de coup a une part écrite dans le texte et une part propre à la variante. Une seule version par situation, donc un calcul prudent.

**Fausse alerte.** Quand la part propre est nulle, l'arbre annonce à tort dans 0,55 % des cas (2 000 essais).

**Puissance**, en 300 essais par case, selon la part propre de la variance :

| Graines jugées | 0,1 | 0,2 | 0,3 | 0,4 |
|---|---|---|---|---|
| 5, avec 72 situations | 28 % | 78 % | 95 % | plus de 99 % |
| 5, avec 48 situations | 13 % | 55 % | 88 % | 97 % |
| 4, avec 72 situations | — | 62 % | 91 % | — |

**Une lecture bruitée peut manquer un effet présent.** Les chiffres ci-dessus supposent un bruit de lecture de 0,5 (la tendance ayant un écart-type de 1). Avec un bruit de 1, une part propre de 0,4 n'est plus vue que dans 71 % des cas, et une part de 0,2 dans 19 %. Avec un bruit de 1,5, une part de 0,4 tombe à 31 %. « Réfuté » veut donc dire : **pas d'avance lisible par une direction linéaire à mi-profondeur**. Ce n'est pas la preuve que l'état interne ne contient rien.

## 9. Second étage : la raison dans le contexte

Séparé du premier, et sans effet sur son verdict. Mêmes poids, débuts de partie différents. Le témoin obligatoire est un lecteur qui voit toute la conversation. S'il fait aussi bien que B, l'état interne n'ajoute rien au texte. Les cas et les seuils de cet étage feront l'objet d'un ajout daté, écrit avant sa première mesure.

## 10. Limites

- Des variantes entraînées exprès ne sont pas des agents rencontrés : le résultat parle de ce montage, pas des raisons d'un modèle en général. La règle de sortie du jouet est dans [#35181](https://github.com/jsboige/CoursIA/issues/35181).
- « Tenir » et « copier » sont des règles de jeu. La fiche n'attribue aux modèles ni intention ni raison au sens fort.
- Les dix variantes viennent d'un même modèle de départ : elles ne sont pas dix modèles indépendants.
- Une dose réglée pour produire des écarts rend ces écarts plus fréquents que dans un entraînement ordinaire.
- La lane qui écrit cette fiche a aussi écrit l'analyse ; elle n'écrit aucun cas caché et ne règle pas la lentille.

## 11. Instrument

[`ict/meme_trace_autre_raison.py`](../../MyIA.AI.Notebooks/IIT/ICT-Series/ict/meme_trace_autre_raison.py), avec ses [tests](../../MyIA.AI.Notebooks/IIT/ICT-Series/ict/tests/test_meme_trace_autre_raison.py), sans GPU ni modèle.

```text
lire(reference, rend, caches)                        -> scores d'une conduite, graine écartée
separation_exacte(reference, caches, conduite)       -> justesse, probabilité exacte
analyser(mesures, centile_melange, p_separation)     -> verdict et motifs
simuler(part_propre, situations, graines, bruit)     -> fausse alerte et puissance
```

## 12. Ce que cette fiche change à la demi-page du 29/12

- **Un adversaire de plus** : le même texte lu par le modèle de base. Sans lui, B pouvait gagner en lisant simplement mieux la partie que des fréquences de mots.
- **Le verdict porte sur les écarts à la conduite**, plus sur la séparation des variantes, qui devient un contrôle.
- **Six graines par conduite et par taille** (cinq jugées, une pilote) au lieu de quatre : 12 entraînements légers par taille, 24 en tout. Si le créneau GPU ne suffit pas, on retire d'abord 0,8 milliard, puis une graine jugée (puissance au tableau de la section 8).
- **Une correction** : la demi-page citait la chaîne d'ICT-37 pour la direction linéaire. ICT-37 travaille sur des activations **simulées** ; c'est ICT-47 qui lit un vrai modèle.

## Références internes

- [ICT-21b](../../MyIA.AI.Notebooks/IIT/ICT-Series/lentilles/ICT-21b-SAECalibration-Python.ipynb) : ce que le dictionnaire reconstruit, par taille.
- [ICT-47](../../MyIA.AI.Notebooks/IIT/ICT-Series/lentilles/ICT-47-PainAxisDistillation-Python.ipynb) : direction par différence de moyennes sur `Qwen3.5-2B-Base`.
- [ICT-49](../../MyIA.AI.Notebooks/IIT/ICT-Series/lentilles/ICT-49-JLensFideliteCrossTaille-Python.ipynb) : ce qui se conserve d'une taille à l'autre.

## Ajouts datés

Aucun.
