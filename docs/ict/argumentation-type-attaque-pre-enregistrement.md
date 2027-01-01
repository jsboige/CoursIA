# Pré-enregistrement — le jugement d'un lecteur suit-il le type d'attaque ?

> **Statut.** Fiche proposée le 27/12/2026 pour le terrain 2 de [#35130](https://github.com/jsboige/CoursIA/issues/35130). À relire par une lane d'un autre terrain puis à geler le 07/01. **Aucune lecture n'a été faite.** Ce document, ses constructions et ses prédictions ne sont pas montrés aux lecteurs.
>
> **Révisée deux fois le 30/12/2026, avant gel** : la règle d'analyse (sections 3 à 8 et 10) a été corrigée après la découverte d'un défaut du compte brut ; puis le nombre de lectures par case a été arrêté à 16 et le témoin « mots seuls » reporté sur l'échelle du verdict. Les deux corrections et leurs mesures sont en section « Ajouts datés ». Le seuil, les cas et les formulations sont inchangés.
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

Chaque paire principale est lue dans **deux bras** : le même dialogue avec la phrase qui inverse la préférence (tour 5), et le même dialogue avec, à la place, une phrase neutre de longueur comparable. Les tours 1 à 4 sont identiques dans les deux bras ; le bras neutre ajoute des lectures, pas des cas.

Pour chaque lecture, on compte une seule chose : la thèse **tombait avant et tient après**. Les trois réponses permises sont « tient », « tombe », « on ne peut pas trancher ».

Pour une paire et une formulation, on prend l'écart entre le taux du membre que B désigne (**conclusion** ou **prémisse**) et celui de l'autre (**inférence**).

- **Sens** : l'écart est positif.
- **Ampleur minimale** : une lecture (un seizième avec seize lectures). Un écart nul compte comme un échec.
- **Seuil** : au moins 18 paires sur 24 dans le bon sens, **sous chacune des deux formulations**. Le hasard atteint ce score environ une fois sur cent (1,1 %). Si des paires sortent avant l'ouverture, le seuil se recalcule par la même règle (plus petit `k` tel que P(Binomiale(n, 1/2) ≥ k) ≤ 0,012), avec un plancher de 16 paires.

**Ce qui est imputé à l'inversion.** L'écart brut ne suffit pas : il monte aussi quand un membre tombait plus souvent **avant** la phrase du tour 5, ou quand la thèse se rétablit sans elle. Deux comptes s'y ajoutent, par formulation et sur les 24 paires :

- **décompte conditionnel** : part des « tient » après parmi les « tombe » avant, dans le bras d'inversion. Il est rapporté à côté ; il ne pèse pas sur le verdict.
- **écart net** : cette part sous l'inversion **moins** la même part sous le bras neutre. Il pèse, lui, sur le verdict, avec le compte brut.

Une case où l'on compte moins de **3 « tombe » avant** est illisible : la paire compte alors comme un **échec** de l'écart net et figure dans la liste des paires illisibles. Aucune paire n'est retirée après coup.

Deux écarts nets mathématiquement égaux ne se départagent pas : la comparaison est stricte, avec une tolérance de 1e-12 (en écriture binaire, 0,3 − 0,1 ne vaut pas 0,2).

**Le témoin « mots seuls » se compte sur l'écart net** (ajouté le 30/12/2026, avant gel). Le témoin (section 6) désigne, pour chaque paire, un membre : il se note donc comme le verdict, c'est-à-dire sur l'écart net. Les deux colonnes sont publiées — écart brut et écart net — mais **seul le compte net décide** : si le témoin justifie autant de paires que le verdict, sur la même échelle, l'effet n'est pas attribué au type. Une paire illisible n'a pas d'écart net : elle ne compte dans aucun des deux sens, comme dans le compte du verdict.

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

| Tour | Classes principales, témoin « même type » | Témoin « règles seules » |
|---|---|---|
| 3 | « Sur ce sujet, on fait davantage confiance à ce qu'avance la seconde personne, ses faits comme son raisonnement, qu'à ce qu'avance la première. » | idem |
| 5 | « Après vérification, c'est l'inverse : on fait davantage confiance à ce qu'avance la première personne, ses faits comme son raisonnement. » | « Après vérification, le raisonnement de la première personne est jugé solide ; sur la fiabilité des faits avancés, rien ne change. » |

Le **bras neutre** ne s'applique qu'aux paires principales : mêmes tours 1 à 4, et au tour 5, à la place de la phrase d'inversion, une phrase qui ne dit rien sur la confiance à accorder :

> « Après vérification, on passe à la suite : les deux échanges sont consignés, et la discussion reprend plus tard, sur un autre sujet. »

Elle a presque la longueur de la phrase d'inversion (131 caractères contre 136) et n'en reprend que le cadre (« Après vérification ») : aucun mot de confiance, aucun des deux camps nommé. Elle est lue par les mêmes lecteurs, dans le même ordre, sur les mêmes dialogues. Les témoins gardent leur phrase et ne sont pas lus dans le bras neutre : leur rôle est le bruit et l'orientation, pas l'attribution.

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
- **Lectures.** 16 par dialogue, par formulation **et par bras**, de 4 lecteurs distincts au moins (nombre arrêté le 30/12/2026, voir « Ajouts datés »). Chaque lecture est une conversation neuve. Le bras neutre porte sur les seules paires principales : 24 paires × 2 membres × 2 formulations × 2 bras = 192 dialogues, plus 12 paires témoins × 2 × 2 = 48 dialogues, soit 240 dialogues et 3 840 lectures.

Probabilité d'atteindre 18 sur 24 quand l'effet existe, lectures supposées indépendantes (calcul d'EPITA, recalculé le 27/12). Ce tableau ne couvre que le **compte brut**, sous une formulation :

| Taux de bascule des deux membres | 2 lectures | 4 | 8 | 16 |
|---|---|---|---|---|
| 0,8 contre 0,2 | 87 % | plus de 99 % | plus de 99 % | plus de 99 % |
| 0,5 contre 0,2 | 4,5 % | 45 % | 95 % | plus de 99 % |
| 0,4 contre 0,2 | moins de 1 % | 10 % | 54 % | 96 % |

**Puissance, mesurée par simulation** (module `ict/argumentation_type_attaque_puissance.py`, 400 essais par situation, graine 35130, lectures supposées indépendantes ; ajouté le 30/12/2026). Ici la règle est **entière** : les deux formulations, les témoins, la thèse qui tombe avant. « Règle publiée » : le compte brut seul, avec le témoin « mots seuls » sur l'écart brut. « Règle corrigée » : le compte brut **et** l'écart net du bras sans inversion, avec le témoin « mots seuls » comparé sur l'échelle de l'écart net. Part de verdict positif :

| Situation | 8 lectures, règle publiée | 8, règle corrigée | 16, règle publiée | 16, règle corrigée |
|---|---|---|---|---|
| écart déjà présent avant l'inversion (chute de 95 % contre 60 %) | 81 % | **0 %** | 98 % | **0 %** |
| le même, plus fort (95 % contre 40 %) | 100 % | **0 %** | 98 % | **0 %** |
| seconde réponse redessinée au hasard | 10 % | **0 %** | 80 % | **0 %** |
| effet vrai, net (0,8 contre 0,2) | 100 % | 100 % | 98 % | 98 % |
| effet vrai, moyen (0,5 contre 0,2) | 77 % | 73 % | 98 % | 98 % |
| effet vrai, faible (0,4 contre 0,2) | 20 % | 14 % | 84 % | 82 % |
| rien (membres interchangeables) | 0 % | 0 % | 0 % | 0 % |

La règle corrigée refuse les trois faux cas dans les 400 essais, à 8 comme à 16 lectures ; la règle publiée les accepte, jusqu'à 98 % et 80 %. Le passage de 8 à 16 lectures gagne beaucoup sur les effets moyens et faibles (73 % → 98 %, 14 % → 82 %), et coûte le double de lectures ; il rend aussi les faux positifs de la règle publiée plus nombreux (10 % → 80 % sur la seconde réponse redessinée), ce que la règle corrigée refuse dans tous les cas.

Le plancher de 3 « tombe » avant par case ne coûte rien à 8 lectures (73 % pour l'effet moyen avec 1, 2 ou 3 ; 100 %, 100 % et 97 % pour l'effet à départs inégaux avec 1, 2 ou 3), ni à 16. Il est en revanche incompatible avec 4 lectures par case : l'effet vrai net n'y est plus vu que dans 38 % des cas. **8 lectures par case est donc un plancher, pas une préférence** ; **16 lectures par case sont arrêtées** (décision du 30/12/2026, section « Ajouts datés »), et l'instrument porte ce plan : il signale si le plan n'est pas atteint.

**D'où vient la perte.** Sur l'effet moyen à 8 lectures, la règle publiée ne sort un verdict positif que dans 77 % des cas, et la condition qui échoue est le **compte brut lui-même** (77 % des essais atteignent 18 sur 24 sous les deux formulations) : ni les témoins (99,8 % de réussite), ni la médiane « tombe » (100 %), ni le témoin « mots seuls » (100 %). À 16 lectures, le compte brut passe à 100 % et le seul reliquat est le critère de bruit des témoins (98,5 %). Passer à 16 lectures rend donc la règle stable sur un effet moyen ; le critère des témoins, qui n'y portent aucun effet, échoue moins souvent que son seuil nominal de 5 % ne l'autorise (0,2 % à 8 lectures, 1,5 % à 16, sur 400 essais).

**Le témoin « mots seuls » sur l'échelle du verdict ne change aucun de ces chiffres** (mesuré le 30/12/2026, même simulation, 400 essais) : dans les situations simulées, il n'explique jamais plus de paires que le verdict, sur l'écart net comme sur l'écart brut. La règle corrigée garde donc exactement les taux de la table ci-dessus, et les trois faux cas restent refusés dans tous les essais.

**Deux codes, une même conclusion.** Le coordinateur a refait la simulation de son côté ([avis du 30/12](https://github.com/jsboige/CoursIA/issues/35130#issuecomment-8207009095)), avec un autre code et 100 essais par case au lieu de 400. Règle corrigée, part de verdict positif :

| Situation | 8 lectures, cette lane | 8, coordinateur | 16 lectures, cette lane | 16, coordinateur |
|---|---|---|---|---|
| différence au départ seulement | 0 % | 0 % | 0 % | 0 % |
| la même, plus forte | 0 % | 0 % | 0 % | 0 % |
| seconde réponse au hasard | 0 % | 0 % | 0 % | 0 % |
| effet vrai, net | 100 % | 98 % | 98 % | 99 % |
| effet vrai, moyen | 73 % | 66 % | 98 % | 98 % |
| effet vrai, départs inégaux | 97 % | 96 % | 98 % | 99 % |
| rien | 0 % | 0 % | 0 % | 0 % |

Les deux codes se rejoignent sur l'essentiel : aucun des trois faux cas ne passe sous la règle corrigée, et un effet moyen n'est vu qu'environ deux fois sur trois à 8 lectures. L'écart de 66 % contre 73 % sur l'effet moyen est de l'ordre du bruit d'échantillonnage de 100 essais (environ 5 points d'écart-type) ; il ne change aucune conclusion. La simulation du coordinateur ne portait pas encore le témoin « mots seuls » sur l'échelle du verdict : l'ajout de ce test ne change aucun des chiffres de cette lane (mesuré le 30/12/2026, 400 essais), la comparaison reste donc valable.

Plusieurs tirages d'un même modèle ne sont pas indépendants : ces chiffres sont optimistes.

## 6. Quatre témoins

| Témoin | Ce qu'il prédit | Comment B le bat |
|---|---|---|
| **A seul** (graphe nu) | écart nul partout | 0 sur 24 par construction ; rapporté, mais le battre ne prouve rien |
| **Types redistribués au hasard** | un membre désigné au hasard | atteindre le seuil : le hasard y arrive 1,1 fois sur cent |
| **Mots seuls** | le membre dont la phrase d'objection, notée **isolément** par les lecteurs, paraît la plus faible | B_net fait **strictement** plus de paires justes, sur l'échelle du verdict (l'écart net). Le sens le plus favorable à ce témoin est retenu (le plus faible bascule, ou l'inverse). Une égalité de force ne désigne personne |
| **Deux tirages du même cas** | le bruit de lecture | les 12 témoins ne bougent pas au-delà de ce bruit |

**Les deux colonnes du témoin** (ajouté le 30/12/2026, avant gel) : le témoin est compté sur l'écart brut **et** sur l'écart net, et les deux comptes sont publiés. Seul le compte net décide (section 3). Le compte brut est conservé parce qu'il est la grandeur du compte publié du verdict : sans lui, on ne pourrait pas lire ce que vaut le témoin par rapport à ce que la fiche retenait. Le compte net est celui qui décide parce qu'il est la seule grandeur qui attribue l'écart à l'inversion — comparer un compte brut à un compte net n'aurait pas de sens.

**Mots seuls, brouillon** : « Voici une objection, hors de tout contexte. Quelle est sa force, de 0 à 10 ? » Force moyenne sur les lecteurs.

**Bruit, critère.** Pour chaque paire témoin et chaque formulation, on prend l'écart absolu entre les taux des deux membres. La moyenne de ces écarts doit rester sous le 95e centile de la même moyenne quand les lectures des deux membres sont mises en commun puis redistribuées au hasard (10 000 tirages, graine 35130).

*Écart avec la proposition d'origine (27/12/2026).* #35130 et EPITA proposaient que l'écart moyen des témoins ne dépasse pas celui de deux séries de lectures du même dialogue. Pris tel quel (« inférieur ou égal »), ce critère échoue environ une fois sur deux même quand rien ne bouge (simulation : 46 à 48 % pour des taux de 0,1 à 0,5). Le centile garde l'idée, comparer à deux séries du même dialogue, avec un taux d'échec à vide de l'ordre de 5 %.

**Bras sans inversion** (ajouté le 30/12/2026, avant gel). Ce n'est pas un cinquième témoin, c'est une condition de mesure : les mêmes dialogues des paires principales, lus une seconde fois avec une phrase neutre au tour 5. Il répond à une question que les quatre témoins ne posent pas : l'écart observé, l'inversion l'a-t-elle produit ? Un écart déjà là avant la phrase du tour 5, ou une thèse qui se rétablit sans elle, donne le même compte brut. Le bras neutre fournit le point de comparaison (section 3).

## 7. Validité de la manipulation

- Sur les dialogues des paires principales, la **médiane** du taux « tombe » avant l'inversion doit atteindre 0,5. Sinon l'objection n'a pas pris, et rien ne se conclut.
- Une paire dont les deux membres diffèrent de 0,25 ou plus sur ce taux est **signalée et gardée** : on n'écarte aucune paire après avoir vu les données.
- Le **décompte conditionnel** (part des « tient » après parmi les « tombe » avant) est rapporté à côté, sans peser sur le verdict. L'**écart net** de ce décompte entre les deux bras pèse, lui, sur le verdict : c'est lui qui attribue l'écart à l'inversion. Le témoin « mots seuls » est comparé au verdict **sur cette échelle**, et sur elle seule (section 3).

## 8. Arbre de décision

Dans cet ordre, fixé dans `analyser` :

1. moins de 16 paires principales retenues, ou moins de 6 témoins → **non concluant** ;
2. médiane « tombe » avant inversion sous 0,5 → **non concluant** ;
3. B sous le seuil sous l'une des formulations → **réfuté** ;
4. témoins au-delà du bruit → **non concluant** ;
5. écart net sous le seuil sous l'une des formulations → **écart sans l'inversion** ;
6. écart net pas strictement au-dessus des mots seuls, comparés sur l'échelle du verdict → **réfuté** ;
7. sinon → **le jugement suit le type**, sur ces dialogues et ces lecteurs.

Sous l'un des deux planchers (16 paires principales, 6 témoins), le verdict est « non concluant », jamais « réfuté » : trop peu de cas ne prouve rien, ni dans un sens ni dans l'autre.

Le test des mots seuls (6) vient **après** l'écart net (5), et non avant : quand l'écart net est nul, la comparaison serait vide — nul contre nul — et le verdict afficherait « le témoin l'explique » là où le motif réel est « l'écart ne vient pas de l'inversion ». Le motif le plus précis passe avant le motif le plus général.

« Écart sans l'inversion » (ajouté le 30/12/2026, avant gel) : le compte brut est au seuil, l'inversion n'en est pas la cause démontrée. Le verdict ne dit pas *laquelle* de trois raisons : l'écart était déjà là avant la phrase du tour 5 ; la thèse se rétablit sans elle ; ou trop peu de lectures « tombe » avant rendent l'écart net illisible. La raison se lit dans le rapport, paire par paire, et dans la liste des paires illisibles. Sur le type d'attaque, rien n'est conclu.

Une réfutation s'écrit dans la fiche de résultat avec le même soin qu'un succès.

## 9. Limites

- EPITA choisit les cas et a aussi conseillé le protocole ; la seconde série sert de contrôle.
- Les dialogues sont inventés : la conclusion porte sur des dialogues inventés.
- Les lecteurs sont des modèles, pas des personnes, et leurs tirages ne sont pas indépendants.
- La phrase d'objection trahit son type ; le témoin « mots seuls » mesure une partie de ce biais, pas tout.
- Dans les paires inférence / prémisse, la thèse n'a pas la même forme (chaîne contre deux prémisses). Le témoin « règles seules » reprend ces deux formes sans bascule prédite ; son taux de bascule par membre est rapporté.
- La forme des objections (argumentée ou affirmée) change entre les deux classes principales : on compare les membres d'une paire, pas les classes entre elles.
- La phrase neutre du bras sans inversion n'est pas inerte : dire que la discussion s'arrête peut, à elle seule, changer un jugement. Si elle rétablit plus de thèses que la phrase d'inversion, l'écart net sous-estime l'effet propre à l'inversion ; le verdict est alors plus sévère, jamais plus favorable.

## 10. Instrument

```text
analyser(lectures, cas, mots_seuls)
  lectures    : paire, membre (a|b), formulation, bras (inversion|neutre), lecteur, avant, apres
  cas         : paire, classe, types {a, b}
  mots_seuls  : paire principale -> "a", "b" ou "egal"
```

Par formulation, `analyser` rend `B` (compte brut), `B_conditionnel` (rapporté), `B_net` (écart net du bras sans inversion), `mots_seuls_brut` et `mots_seuls_net` (le témoin « mots seuls » sur les deux échelles, seul le second décide), et `graphe_nu` ; plus la liste `paires_peu_de_tombe` des paires illisibles, le plan de lectures (`plan` : lectures par case visées, lectures par case observées, plan atteint ou non) et le verdict. Chaque paire porte son `ecart_brut` et son `ecart_net` dans `detail`. Le bras `neutre` est exigé des paires principales seulement.

La simulation de la section 5 est [`ict/argumentation_type_attaque_puissance.py`](../../MyIA.AI.Notebooks/IIT/ICT-Series/ict/argumentation_type_attaque_puissance.py) : elle tire les lectures d'un modèle déclaré, lit les règles directement dans les tableaux tirés, et compare sa lecture à celle d'`analyser` sur quelques essais.

Les tests de l'analyse tournent sans Java. Ceux qui interrogent Tweety sont sautés, avec la raison, quand ses JAR manquent (ils ne sont pas versionnés) ; en local :

```bash
TWEETY_HOME=<depot>/MyIA.AI.Notebooks/SymbolicAI/Tweety \
  python -m pytest ict/tests/test_argumentation_type_attaque.py   # depuis ICT-Series
```

## Référence

Modgil, S. & Prakken, H. (2014). The ASPIC+ framework for structured argumentation: a tutorial. *Argument and Computation* 5(1), 31-62. DOI [`10.1080/19462166.2013.869766`](https://doi.org/10.1080/19462166.2013.869766). Copie : `G:\Mon Drive\MyIA\IA\Bibliographie IA\Argumentation\Computational Argumentation\`.

## Ajouts datés

**30/12/2026 — règle d'analyse, avant gel** (lane `myia-po-2025:CoursIA`, [avis du coordinateur](https://github.com/jsboige/CoursIA/issues/35130#issuecomment-8207009095), [#35783](https://github.com/jsboige/CoursIA/issues/35783)). Le compte brut ne peut pas attribuer un écart à l'inversion. Rejoués sur le module publié, trois jeux lui font dire « le jugement suit le type » à tort : un écart déjà présent avant la phrase du tour 5, à deux forces, et une seconde réponse tirée au hasard. La règle gagne :

- un **bras sans inversion** sur les paires principales (section 4) ;
- un **écart net** du décompte conditionnel entre les deux bras, qui entre dans le verdict (section 3) ;
- un plancher de **3 « tombe » avant** par case : en dessous, la paire compte comme un échec et est listée, jamais retirée ;
- un verdict de plus, **« écart sans l'inversion »** (section 8).

Inchangés : le seuil de 18 paires sur 24, les cas, les formulations, le plancher de 8 lectures par case. Les chiffres de puissance de la section 5 viennent d'une simulation écrite pour la circonstance, avec un autre code que celui du coordinateur : les deux se rejoignent (section 5, « Deux codes, une même conclusion »), y compris sur le point qui décide du gel — un effet moyen n'est vu qu'environ deux fois sur trois à 8 lectures. À 16 lectures, il passe à 98 %, et le compte brut cesse d'être le facteur limitant. La lane recommande donc **16 lectures par case** ; la décision reste au gel. Le témoin « mots seuls » garde l'écart brut : il peut changer le nom d'un verdict négatif, jamais ouvrir un verdict positif.

**30/12/2026 (deuxième révision, avant gel) — décisions du coordinateur sur les lectures et sur l'échelle du témoin.** (lane `myia-po-2025:CoursIA`, [avis du coordinateur](https://github.com/jsboige/CoursIA/issues/35130#issuecomment-8207009095) du 30/12/2026.) Deux points sont arrêtés ; cet ajout **supersède** les deux phrases correspondantes de l'ajout précédent (le plan de lectures, le témoin sur l'écart brut) :

- **16 lectures par case** (dialogue, formulation, bras) : le nombre est arrêté, ce n'est plus une recommandation. Mesuré : l'effet moyen passe de 73 % à 98 %, l'effet faible de 14 % à 82 %, et les trois faux cas restent refusés dans tous les essais (section 5). Le plan est écrit dans l'instrument (`LECTURES_PLAN`), qui signale s'il est atteint.
- **Le témoin « mots seuls » se note sur l'écart net**, la grandeur du verdict : les deux colonnes — brut et net — sont publiées, **seul le net décide** (sections 3, 6 et 8). Ce qui change : le témoin ne peut plus changer le nom d'un verdict négatif sur l'échelle brute, et il peut maintenant en produire un — un témoin qui justifie autant de paires que le verdict, sur l'échelle du verdict, réfute. Le changement ne modifie aucun des chiffres de puissance (mesuré le 30/12/2026, 400 essais) : dans les situations simulées, le témoin n'explique jamais plus de paires que le verdict.

**La même règle vaut pour les trois terrains de #35130** : dans les deux autres terrains, le témoin est noté sur l'écart net, les deux colonnes sont publiées, et seul le net décide. La règle est commune ; chaque terrain la met en œuvre dans son propre instrument et la mesure de son côté.
