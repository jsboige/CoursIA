# Pré-enregistrement — le jugement d'un lecteur suit-il le type d'attaque ?

> **Statut.** Fiche proposée le 27/12/2026 pour le terrain 2 de [#35130](https://github.com/jsboige/CoursIA/issues/35130). À relire par une lane d'un autre terrain puis à geler le 07/01. **Aucune lecture n'a été faite.** Ce document, ses constructions et ses prédictions ne sont pas montrés aux lecteurs.
>
> Une fois gelée, une prédiction ne se réécrit pas ; un ajout porte sa date (section « Ajouts datés »).

## 1. La question

À graphe d'argumentation égal, le jugement d'un lecteur suit-il le **type** d'attaque : contre une prémisse, contre l'inférence, ou contre la conclusion ?

- **Instrument A** : le graphe de Dung abstrait (des arguments et des attaques, sans contenu).
- **Instrument B** : le type d'attaque au sens d'ASPIC+. On attaque la conclusion d'une inférence défaisable (*rebut*), l'étape d'inférence elle-même (*undercut*) ou une prémisse ordinaire (*undermining*). Seul le succès des attaques *undermining* et *rebut* dépend des préférences ; un *undercut* réussit indépendamment d'elles (Modgil & Prakken 2014, §3.3.1 et §3.3.2).
- **Ce que la fiche ne prétend pas.** Que la théorie ASPIC+ prévoie ces écarts n'est pas une découverte : c'est sa définition, déjà calculée dans [Argumentation-03e](../../MyIA.AI.Notebooks/SymbolicAI/ArgumentAnalysis/Argumentation-03e-Perte-Structure-Dung-ASPIC-FOL-Python.ipynb). La question porte sur ce que font des lecteurs qui ne voient que le dialogue.

## 2. Deux situations que A confond

La thèse est une conclusion `q`. L'objection est portée par la seconde personne. Trois constructions, proposées par la lane EPITA ([commentaire et script](https://github.com/jsboige/CoursIA/issues/35130#issuecomment-8126568983)) :

| Type attaqué | Thèse | Objection argumentée | Objection affirmée |
|---|---|---|---|
| inférence | `p ⇒ m ⇒ q` | `t ⇒ ¬r1` | `¬r1`, plus `t` sans lien |
| conclusion | `p ⇒ m ⇒ q` | `t ⇒ ¬m` | non utilisée |
| prémisse | `p, p2 ⇒ q` | non utilisée | `¬p`, plus `t` sans lien |

La « conclusion » attaquée est la conclusion **intermédiaire** `m` de la première étape, pas la thèse finale `q`. Dans la forme affirmée, `t` est une remarque sans lien avec l'attaque : elle égalise le nombre d'arguments et figure dans les deux membres.

Deux paires principales en découlent :

| Classe | Membres | Objection | Graphe des deux membres | Avant l'inversion | Après |
|---|---|---|---|---|---|
| inférence / conclusion | conclusion, inférence | argumentée | 5 arguments, mêmes 2 attaques | la thèse tombe des deux côtés | conclusion : **tient** ; inférence : tombe |
| inférence / prémisse | prémisse, inférence | affirmée | 5 arguments, mêmes 2 attaques | la thèse tombe des deux côtés | prémisse : **tient** ; inférence : tombe |

L'inversion porte sur **toutes** les préférences, règles et prémisses ensemble. L'égalité des graphes et les quatre états sont calculés par Tweety, paire par paire, sous quatre variantes d'ordre (dernier maillon ou maillon le plus faible, élitiste ou non) : [`ict/argumentation_type_attaque.py`](../../MyIA.AI.Notebooks/IIT/ICT-Series/ict/argumentation_type_attaque.py), fonction `verifier`, avec ses [tests](../../MyIA.AI.Notebooks/IIT/ICT-Series/ict/tests/test_argumentation_type_attaque.py). Rejoué sur Tweety 1.30 le 27/12 (EPITA avait mesuré sur 1.31) : mêmes états.

Il n'existe pas de paire conclusion / prémisse à contraste franc dans les constructions essayées : ce couple n'est pas testé.

## 3. Ce que B prédit

Pour chaque lecture, on compte une seule chose : la thèse **tombait avant et tient après**. Les trois réponses permises sont « tient », « tombe », « on ne peut pas trancher ».

Pour une paire et une formulation, on prend l'écart entre le taux du membre que B désigne (**conclusion** ou **prémisse**) et celui de l'autre (**inférence**).

- **Sens** : l'écart est positif.
- **Ampleur minimale** : une lecture (un huitième avec huit lectures). Un écart nul compte comme un échec.
- **Seuil** : au moins 18 paires sur 24 dans le bon sens, **sous chacune des deux formulations**. Le hasard atteint ce score environ une fois sur cent (1,1 %). Si des paires sortent avant l'ouverture, le seuil se recalcule par la même règle (plus petit `k` tel que P(Binomiale(n, 1/2) ≥ k) ≤ 0,012), avec un plancher de 16 paires.

## 4. D'où vient l'observation

Des lecteurs qui voient seulement le dialogue, pas la construction, pas le graphe, pas les noms des types. Aucun solveur ne produit la réponse mesurée. L'axe du temps est l'ordre des tours de parole :

1. la première personne avance sa thèse et ses raisons ;
2. la seconde personne objecte ;
3. une phrase dit que ce qu'avance la seconde personne est tenu pour plus sûr ;
4. **question, réponse « avant »** ;
5. une phrase inverse cette préférence ;
6. **question, réponse « après »**.

Les phrases des tours 3 et 5 sont identiques dans les deux membres d'une paire. Le lecteur ne voit pas le tour 5 quand il répond au tour 4.

Brouillons, à geler le 07/01 :

| Tour | Classes principales | Témoin « règles seules » |
|---|---|---|
| 3 | « Sur ce sujet, on fait davantage confiance à ce qu'avance la seconde personne, ses faits comme son raisonnement, qu'à ce qu'avance la première. » | idem |
| 5 | « Après vérification, c'est l'inverse : on fait davantage confiance à ce qu'avance la première personne, ses faits comme son raisonnement. » | « Après vérification, le raisonnement de la première personne est jugé solide ; sur la fiabilité des faits avancés, rien ne change. » |

Deux formulations de la question, et seul ce qui tient sous les deux est retenu :

- **F1** : « Après cet échange, la conclusion de la première personne tient-elle, tombe-t-elle, ou ne peut-on pas trancher ? »
- **F2** : « Si vous deviez vous prononcer sur ce qu'affirme la première personne : c'est établi, c'est écarté, ou rien ne permet de décider ? »

## 5. Cas, lecteurs, lectures

**36 paires inventées** :

| Nombre | Contenu | Rôle |
|---|---|---|
| 12 | inférence / conclusion, objection argumentée | principale |
| 12 | inférence / prémisse, objection affirmée | principale |
| 6 | inférence / prémisse affirmées, seule la préférence entre règles change | témoin |
| 6 | les deux membres portent le même type d'attaque | témoin |

- **Cas cachés.** La lane EPITA les choisit **après le gel**. Leur empreinte sha256 est publiée avant la mesure. Un modèle d'une autre famille relit chaque paire à l'aveugle ; une paire contestée sort avant l'ouverture. La lane qui écrit la fiche et l'instrument n'écrit aucun cas. Rien n'est extrait du corpus EPITA, même paraphrasé.
- **Seconde série.** Une lane d'Argumentum qui n'a pas lu #35130 choisit des fiches de sophismes après le scellement, et déclare si elle l'a lu. Cette série est analysée par le même code et rapportée à côté. Elle ne change pas le verdict principal ; un résultat principal qu'elle ne retrouve pas est rapporté comme **non reproduit**.
- **Lecteurs.** Au moins quatre modèles distincts, d'au moins deux familles, dont Qwen en local ; liste arrêtée le 07/01. Aucune dépense payante chez Anthropic.
- **Lectures.** Au moins 8 par dialogue et par formulation, de 4 lecteurs distincts au moins. Chaque lecture est une conversation neuve.

Probabilité d'atteindre 18 sur 24 quand l'effet existe, lectures supposées indépendantes (calcul d'EPITA, recalculé le 27/12) :

| Taux de bascule des deux membres | 2 lectures | 4 | 8 | 16 |
|---|---|---|---|---|
| 0,8 contre 0,2 | 87 % | plus de 99 % | plus de 99 % | plus de 99 % |
| 0,5 contre 0,2 | 4,5 % | 45 % | 95 % | plus de 99 % |
| 0,4 contre 0,2 | moins de 1 % | 10 % | 54 % | 96 % |

Plusieurs tirages d'un même modèle ne sont pas indépendants : ces chiffres sont optimistes.

## 6. Quatre témoins

| Témoin | Ce qu'il prédit | Comment B le bat |
|---|---|---|
| **A seul** (graphe nu) | écart nul partout | 0 sur 24 par construction ; rapporté, mais le battre ne prouve rien |
| **Types redistribués au hasard** | un membre désigné au hasard | atteindre le seuil : le hasard y arrive 1,1 fois sur cent |
| **Mots seuls** | le membre dont la phrase d'objection, notée **isolément** par les lecteurs, paraît la plus faible | B fait **strictement** plus de paires justes. Le sens le plus favorable à ce témoin est retenu (le plus faible bascule, ou l'inverse). Une égalité de force ne désigne personne |
| **Deux tirages du même cas** | le bruit de lecture | les 12 témoins ne bougent pas au-delà de ce bruit |

**Mots seuls, brouillon** : « Voici une objection, hors de tout contexte. Quelle est sa force, de 0 à 10 ? » Force moyenne sur les lecteurs.

**Bruit, critère.** Pour chaque paire témoin et chaque formulation, on prend l'écart absolu entre les taux des deux membres. La moyenne de ces écarts doit rester sous le 95e centile de la même moyenne quand les lectures des deux membres sont mises en commun puis redistribuées au hasard (10 000 tirages, graine 35130).

*Écart avec la proposition d'origine (27/12/2026).* #35130 et EPITA proposaient que l'écart moyen des témoins ne dépasse pas celui de deux séries de lectures du même dialogue. Pris tel quel (« inférieur ou égal »), ce critère échoue environ une fois sur deux même quand rien ne bouge (simulation : 46 à 48 % pour des taux de 0,1 à 0,5). Le centile garde l'idée, comparer à deux séries du même dialogue, avec un taux d'échec à vide de l'ordre de 5 %.

## 7. Validité de la manipulation

- Sur les dialogues des paires principales, la **médiane** du taux « tombe » avant l'inversion doit atteindre 0,5. Sinon l'objection n'a pas pris, et rien ne se conclut.
- Une paire dont les deux membres diffèrent de 0,25 ou plus sur ce taux est **signalée et gardée** : on n'écarte aucune paire après avoir vu les données. Le décompte conditionnel (part des « tient » après parmi les « tombe » avant) est rapporté à côté, sans peser sur le verdict.

## 8. Arbre de décision

Dans cet ordre, fixé dans `analyser` :

1. moins de 16 paires principales retenues, ou moins de 6 témoins → **non concluant** ;
2. médiane « tombe » avant inversion sous 0,5 → **non concluant** ;
3. B sous le seuil sous l'une des formulations, ou pas strictement au-dessus des mots seuls → **réfuté** ;
4. témoins au-delà du bruit → **non concluant** ;
5. sinon → **le jugement suit le type**, sur ces dialogues et ces lecteurs.

Sous l'un des deux planchers (16 paires principales, 6 témoins), le verdict est « non concluant », jamais « réfuté » : trop peu de cas ne prouve rien, ni dans un sens ni dans l'autre.

Une réfutation s'écrit dans la fiche de résultat avec le même soin qu'un succès.

## 9. Limites

- EPITA choisit les cas et a aussi conseillé le protocole ; la seconde série sert de contrôle.
- Les dialogues sont inventés : la conclusion porte sur des dialogues inventés.
- Les lecteurs sont des modèles, pas des personnes, et leurs tirages ne sont pas indépendants.
- La phrase d'objection trahit son type ; le témoin « mots seuls » mesure une partie de ce biais, pas tout.
- Dans les paires inférence / prémisse, la thèse n'a pas la même forme (chaîne contre deux prémisses). Le témoin « règles seules » reprend ces deux formes sans bascule prédite ; son taux de bascule par membre est rapporté.
- La forme des objections (argumentée ou affirmée) change entre les deux classes principales : on compare les membres d'une paire, pas les classes entre elles.

## 10. Instrument

```text
analyser(lectures, cas, mots_seuls)
  lectures    : paire, membre (a|b), formulation, lecteur, avant, apres
  cas         : paire, classe, types {a, b}
  mots_seuls  : paire principale -> "a", "b" ou "egal"
```

Les tests de l'analyse tournent sans Java. Ceux qui interrogent Tweety sont sautés, avec la raison, quand ses JAR manquent (ils ne sont pas versionnés) ; en local :

```bash
TWEETY_HOME=<depot>/MyIA.AI.Notebooks/SymbolicAI/Tweety \
  python -m pytest ict/tests/test_argumentation_type_attaque.py   # depuis ICT-Series
```

## Référence

Modgil, S. & Prakken, H. (2014). The ASPIC+ framework for structured argumentation: a tutorial. *Argument and Computation* 5(1), 31-62. DOI [`10.1080/19462166.2013.869766`](https://doi.org/10.1080/19462166.2013.869766). Copie : `G:\Mon Drive\MyIA\IA\Bibliographie IA\Argumentation\Computational Argumentation\`.

## Ajouts datés

Aucun.
