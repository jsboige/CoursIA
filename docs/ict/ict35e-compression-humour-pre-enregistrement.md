# ICT-35e — « humour = plaisir de compression » : protocole scellé avant la mesure

**Statut :** critères écrits avant le premier calcul et non déplacés depuis ; **non aveugle à l'effet** (un seul corpus, calibration au §8). Après la première exécution du carnet, l'annexe de calibration a été corrigée (§8) et un diagnostic **post hoc** a été ajouté (§9) : ni l'un ni l'autre ne déplacent un critère du §4, qui est inchangé.
**Dates (UTC) :** critères, 2026-12-06 ; corrections de l'annexe et §9, 2026-12-06 et 2026-12-07, après la première exécution du carnet.
**Issue :** #30657 (concern du mainteneur, volet 1). Volet 2 (verdict de non-dégénérescence) : commentaire `[ACTION]` id `7465626188`.
**Sous-série :** ICT-35 (HumorCausalProbe-Pilot) · 35b (HumorCausalPairs-SAE) · 35c (HumorDepthProfile-SAE) · 35d (HumorTypologyBreakdown-SAE) · **35e (ce carnet)**.

---

## 1. La phrase à tester, et sa source

Giulio Ruffini n'est pas la source de cette hypothèse : la formulation « humour = plaisir de compression » vient de Jürgen Schmidhuber, section **2.16 « Jokes and Other Sources of Fun »** de *Driven by Compression Progress* (2009). Le passage, verbatim :

> « Just like other entertainers and artists, comedians also tend to combine well-known concepts in a novel way such that the observer's subjective description of the result is shorter than the sum of the lengths of the descriptions of the parts, due to some previously unnoticed regularity shared by the parts. »

Copie archivée (gisement, 537 077 octets, SHA-256 `e971d466392c52f0a5212fcacc022c1cffab16fcf120ff25106bd71ed685557d`) : `G:\Mon Drive\MyIA\IA\Bibliographie IA\MachineLearning\Deep Learning Foundations\2009 - Schmidhuber - Driven by Compression Progress (arXiv 0812.4360v2).pdf`, §2.16, page 12 du PDF.

Trois éléments de la phrase sont opérationnels, et un seul est mesurable au niveau de surface :

1. **description jointe plus courte que la somme des parties** — c'est l'élément que ce carnet mesure ;
2. **régularité partagée par les parties** — mesurée ici comme l'aide que le *setup* apporte au codage de la *chute* ;
3. **régularité auparavant inaperçue** — non mesurée ici : un code de surface ne modélise pas la découverte sémantique. Ce qui est mesuré à sa place est la conséquence observable : une chute inaperçue doit être **coûteuse** pour un modèle qui n'a vu que le setup.

## 2. Matériel

Les **30 paires** du banc humour consolidé (`GameTheory/humour_banc/`, organe chargé par `ict.humor_pairs`) : pour chaque paire `joke-pXX`, le carnet reçoit

- `setup` — le préfixe commun, identique dans les trois variantes par construction (assertion de l'organe) ;
- `humour` — le texte committé, qui se termine par la chute ;
- `unfun` — la même blague, chute **neutralisée** ;
- `ctrl_edit` — contrôle de **distance d'édition** : autre continuation cohérente non humorale, de taille comparable (contrat de l'organe). L'égalité de longueur n'est pas garantie.

Longueurs mesurées (calibration, §8) : 9 à 23 mots, 49 à 124 caractères. Typologie figée (`load_typology`) : `pun` 13, `topical` 12, `sociale` 5 ; 5 paires sont en outre annotées `borderline`, ce qui laisse 11, 11 et 3 paires hors de ces cas discutés.

**Ce que le corpus contrôle déjà, et ce qu'il ne contrôle pas.** Le `ctrl_edit` contrôle la position de l'édition : le setup est commun aux trois variantes, exactement. Il ne contrôle ni la longueur ni la **plausibilité** : les `unfun` ont été écrits par un humain comme des continuations neutres, donc ils sont plausibles par construction. Conséquence, écrite avant la mesure : **un écart en faveur de `unfun` est attendu même si l'hypothèse de Schmidhuber est fausse**, et c'est pourquoi le critère porte sur la comparaison au `ctrl_edit` (H4) et non sur le seul signe de H1.

*Correction après la première exécution du carnet.* La première version de ce paragraphe attribuait au `ctrl_edit` un contrôle de longueur (« même longueur, contenu différent »), que l'organe ne garantit pas. C'est précisément par cette porte qu'entre le confondant que le §9 mesure.

## 3. Instrument

Deux tokenisations **déclarées sur le corpus entier** (jamais sur une variante) :

- **mots** : minuscules, séquences de lettres accentuées, chiffres ; alphabet de 384 types ;
- **caractères** : minuscules, alphabet de 53 symboles.

Modèle : code prédictif **KT** (Krichevsky-Trofimov, alpha = 0,5) d'ordre 1 appris sur une séquence, coût en bits `-log2 p(b | a)` du symbole suivant. Trois quantités par variante :

| symbole | définition | ce qu'elle mesure |
|---|---|---|
| `E_fwd` | coût de la **chute** sous un modèle appris sur le **setup seul** | la surprise de la chute, sans connaissance du reste |
| `E_retro` | idem, modèle appris sur le **texte entier** avec **retrait de l'occurrence courante** (leave-one-out) | ce que le texte lui-même rétrodit de sa chute |
| `E_blank` | coût de la chute sous un modèle **vide** (uniforme 1/K) | le point zéro, sans aucun apprentissage |

**Théorème d'instrument, vérifié et non supposé.** Le setup est identique dans les trois variantes et le modèle de `E_fwd` n'est appris que sur lui : le coût du setup est donc identique, et **toute** différence entre variantes vient de la chute. Le carnet vérifie cette annulation (écart de coût du setup entre variantes : exactement `0,0` bit) et réconcilie ses coûts avec ceux de l'organe `ict.mdl.two_part_code` (écart : `0,0` bit).

**Économie de bits (forme de Schmidhuber).** `S = E_blank − E_fwd` est le nombre de bits que le setup **épargne** à la chute : c'est la « régularité partagée par les parties », telle que la mesure un code de surface. `S > 0` est trivial pour tout texte français ; le test ne porte donc pas sur la positivité absolue mais sur le **différentiel** entre variantes.

## 4. Hypothèses et critères (scellés)

Signe : `D = E_fwd(unfun) − E_fwd(humour)`. `D > 0` signifie que la chute de la blague coûte **moins** que sa neutralisation, donc que le setup l'annonce mieux — c'est la prédiction de Schmidhuber.

| # | Hypothèse | Critère de confirmation | Ce qui la réfute |
|---|---|---|---|
| **H1** (primaire, Schmidhuber §2.16) | la chute de la blague réutilise **plus** de régularité du setup que sa neutralisation | **médiane de `D` ≥ +1 bit** dans **les deux** tokenisations, et test de permutation apparié `p ≤ 0,05` (un côté) | médiane `D` négative ou < +1 bit dans l'une des deux tokenisations |
| **H2** (secondaire, non bloquante) | si H1 échoue, le **signe** de `D` départage les deux lectures : `D < 0` = incongruence sans compression | lecture seulement, aucun seuil | — |
| **H3** (rétrodiction) | le texte de la blague **absorbe** sa chute mieux que la neutralisation : `G = [E_retro(h) − E_fwd(h)] − [E_retro(u) − E_fwd(u)] ≤ −1 bit` | idem dans **les deux** tokenisations | `G ≥ 0` dans l'une des deux |
| **H4** (spécificité) | l'effet est propre à la neutralisation, pas à toute réécriture : `D − D_ctrl ≤ −2 bits`, `D_ctrl = E_fwd(ctrl_edit) − E_fwd(humour)` | **une** tokenisation suffit (secondaire, déclarée ainsi) | `D − D_ctrl ≥ 0` là où `D` est mesuré |

**Comment les seuils sont fixés.** `+1` et `−1` bit sont des **effets minimaux d'intérêt** (un dixième de mot d'écart typique), pas des seuils statistiques : la signification est portée par le test de permutation (4 000 tirages appariés, graine 42, α = 0,05 unilatéral). Le plancher de bruit est **mesuré** et non supposé : voir §8, où la dispersion du null de permutation vaut `±7,5` bits sur la moyenne. Le seuil de signification est donc celui du null ; les seuils d'intérêt sont en dessous, ce qui rend le test conservateur.

**Règle de décision.** Aucun critère n'est déplacé après la mesure. Si un critère échoue, il échoue, et le carnet le rapporte tel quel, avec la valeur mesurée. Un verdict partiel est un verdict.

## 5. Contrôles (tous exécutés, tous dans une sortie committée)

| contrôle | ce qu'il doit montrer | ce qu'il exclut |
|---|---|---|
| **identité** : `E(humour) − E(humour)` | exactement `0,0` bit | un biais d'arrondi ou d'état d'adaptation |
| **annulation du setup** | écart maximal du coût de modèle du setup entre variantes d'une même paire : exactement `0,0` | qu'une différence vienne d'autre chose que de la chute |
| **réconciliation avec l'organe** | écart entre les coûts du carnet et ceux de `ict.mdl.two_part_code` : `0,0` bit | une réimplémentation qui divergerait de l'organe |
| **témoin positif** (mots) | à longueur égale, une chute qui répète le setup coûte moins qu'une chute de mots inconnus | un instrument incapable de voir une régularité |
| **`ctrl_edit`** | `D_ctrl` proche de `0` et `D − D_ctrl < 0` | un simple effet de longueur ou de position |
| **appariement croisé** : `humour_i` contre `unfun_{i+1}` | à la **médiane**, l'effet **ne se reproduit pas** (signe inversé ou magnitude très différente) | un artefact de comparaison « toute paire donne le même signe » |
| **fin mélangée** (même sac de symboles, ordre détruit) | coût **supérieur** à la vraie fin | un effet de simple fréquence de symboles |
| **proxies de compression de la série** (`zlib_len`, `lz76_count`, `lz78_count`, `h0`) | mesurés **aveugles** à cette échelle : différentiels de médiane `+0,0010` octet par caractère (`zlib_len`), `−0,0032` et `−0,0023` phrase par caractère (`LZ76`, `LZ78`), `−0,0491` bit par caractère (`h0`) | la tentation de conclure « pas de compression » avec un instrument incapable de voir une différence |

L'appariement croisé est **cyclique** : sa moyenne est identique à celle de l'appariement vrai, par télescopage (`mean(unfun) − mean(humour)` dans les deux cas). Le contrôle ne se lit donc que sur la médiane et sur les signes, jamais sur la moyenne.

## 6. Ce que le carnet ne prétend pas

- Il ne mesure pas la **découverte sémantique** (« Oct 31 == Dec 25 » exige de savoir qu'Halloween est le 31 octobre) : un code de surface ne peut pas voir cette régularité, et le carnet le dit au lieu de le pallier.
- Il ne généralise pas au-delà de 30 paires courtes, écrites pour une sonde SAE (35b), pas pour un banc de compression.
- Il ne teste pas l'effet d'un **compresseur plus puissant** : `LZMA`, `PPM` ou un modèle de langue neuronal changeraient la valeur absolue des bits. Le protocole porte sur le **différentiel** entre variantes, qui est plus robuste, mais il n'est pas invariant au compresseur.

## 7. Ce qui rendrait le résultat dégénéré, et comment le carnet l'exclut

Un carnet dégénéré serait : des constantes présentées comme des mesures, des sorties qui ne dépendent pas de l'entrée, un témoin qui ne fait rien taire. Le carnet doit donc produire, dans ses sorties committées :

1. une **dispersion** non nulle des coûts par paire (les textes ne sont pas des constantes) ;
2. un **contrôle croisé** qui se comporte différemment du vrai appariement ;
3. un **contrôle identité** à zéro exact, pour prouver que le zéro est atteignable ;
4. une **variation** des grandeurs quand on change de tokenisation.

Si l'une de ces quatre conditions manque, le carnet est dégénéré et ne doit pas être livré.

## 8. Annexe de calibration — mesure préalable, sur le même corpus, avec l'instrument définitif

**Le protocole n'est pas aveugle à l'effet.** Il n'existe qu'un seul corpus de 30 paires courtes, et l'instrument a été calibré dessus avant que le carnet ne soit écrit. Les critères du §4 (H1 à H4) ont été écrits **avant** le premier calcul et n'ont pas été déplacés depuis ; les valeurs ci-dessous disent au lecteur ce qu'ils vont trouver, pour qu'il ne lise pas le verdict comme une confirmation aveugle.

Le prototype qui a servi à la première calibration portait deux erreurs d'instrument, toutes deux trouvées par les tests du module avant le scellement, et toutes deux corrigées :

- le coût « avant » codait aussi la zone du setup sous un modèle qui contenait déjà ses transitions (fuite) : la zone commune est désormais hors de toute comparaison, et son annulation est vérifiée (`setup_annulation` vaut exactement `0,0`) ;
- le coût « vide » était lu dans `two_part_code(..., split=0.0)`, qui tient **tout le texte** à l'écart, setup compris : il portait sur 83 transitions là où le coût « avant » en portait 27. Il vaut désormais `log2(K)` par transition **de la chute**.

Valeurs de calibration (médiane sur 30 paires, sauf mention) :

| grandeur | mots (384 types) | caractères (53 symboles) |
|---|---|---|
| symboles de chute | `6` | `33` |
| économie `S = E_blank − E_fwd`, humour | `−0,00` bit | `10,76` bits |
| `D = E_fwd(unfun) − E_fwd(humour)` | `−7,80` bit · moyenne `−7,96` · `7` positifs / `18` négatifs / `5` nuls | `−14,57` bit · moyenne `−16,97` · `13` / `17` / `0` |
| intervalle de bootstrap de la médiane de `D` (10 000 tirages, graine 7) | `[−8,58 ; 0,00]` | `[−43,36 ; +12,76]` |
| test des signes, unilatéral | `p = 0,0216` | `p = 0,2923` |
| permutation appariée sur la moyenne (4 000 tirages, graine 42) | `p = 0,0387` · p05 `−7,49` · p95 `+7,49` | `p = 0,0850` · p05 `−20,50` · p95 `+20,43` |
| `D_ctrl` | `−0,00` bit | `−9,53` bit |
| `D − D_ctrl` | `−0,00` bit | `−2,93` bit |
| appariement croisé | `+8,58` bit | `+1,00` bit |
| gain de rétrodiction `E_retro − E_fwd`, humour | `0,00` bit | `−2,54` bits |
| `G` (écart de ce gain, humour contre neutralisation) | `0,00` bit | `+0,25` bit |
| fin mélangée moins vraie fin (`E_fwd`) | `0,00` bit (`24` nuls sur `30`) | `+7,30` bits (`28` positifs sur `30`) |
| part des cinq plus grands écarts absolus de `D` dans la somme | `0,47` | `0,41` |

*Correction après la première exécution du carnet.* La ligne `G` était reportée avec la convention de signe inverse de celle du §4 (`−0,25`). Elle est rétablie dans la convention du protocole, `gain(humour) − gain(unfun)` : `+0,25`.

Ce que la calibration établit, et que le protocole utilise :

- **l'échelle du mot est presque aveugle** : six symboles de chute ne portent presque aucun bigramme répété — gain de rétrodiction nul partout, mélange de la fin sans effet sur 24 paires sur 30 ;
- **l'échelle du caractère voit l'ordre** (le mélange de la fin coûte `+7,30` bits) mais a une dispersion très supérieure à l'effet (écart-type `65,8` bits pour une médiane de `−14,57`) ;
- **les proxys de compression de la série sont aveugles à cette échelle** : `zlib_len` exige de l'ASCII (le texte brut lève `UnicodeEncodeError`) et, appliqué au texte plié, raccourcit le texte de `4` octets en médiane (de `−26` à `+7`) ; leurs différentiels médians valent `+0,0010` octet par caractère (`zlib`), `−0,0032` et `−0,0023` phrase par caractère (`LZ76`, `LZ78`), `−0,0491` bit par caractère (`h0`), chacun plus petit en valeur absolue que son écart-type (`0,0612`, `0,0275`, `0,0237`, `0,1096`) ;
- le null de permutation a une demi-largeur de `7,5` bits (mots) et `20,5` bits (caractères) : la moyenne observée passe juste sous le seuil en mots et ne passe pas en caractères.

*Correction après la première exécution du carnet.* La première version affirmait des « dispersions dix à vingt fois plus grandes » et une longueur zlib « égale ou supérieure à celle du texte » : les sorties du carnet disent l'inverse ; les valeurs ci-dessus sont les siennes.

**Conséquence écrite avant le carnet.** Les intervalles de bootstrap de la médiane contiennent `0` dans les deux tokenisations. Le carnet ne pourra donc pas établir la lecture opposée (l'incongruence) comme un résultat : il pourra seulement constater que la prédiction de Schmidhuber n'est pas satisfaite à cette échelle.

**Découpe exploratoire, déclarée post hoc.** La typologie figée du banc (`pun`, `topical`, `sociale`) n'entre pas dans les critères. La calibration la signale parce qu'elle éclaire la non-signification de l'agrégat : en caractères, la médiane de `D` vaut `+13,98` bits sur les jeux de mots (`3` négatifs sur `11`) et `−16,50` sur les blagues topicales (`7` sur `11`). Lue en coût total, l'agrégat semble mélanger deux populations de signe opposé. Aucun test confirmatoire n'est pré-registré sur cette découpe : le carnet la rapporte comme une piste, avec son intervalle, pas comme un résultat. Le §9 montre que cette opposition est d'abord une opposition de longueur.

## 9. Diagnostic post hoc — ajouté après la première exécution du carnet

La première exécution donnait `D < 0` dans les deux tokenisations : la chute neutralisée coûte **moins** que la blague. Le protocole ne dit rien de la cause de ce signe. Le diagnostic ci-dessous a été écrit **après** cette exécution. Il ne modifie aucun critère du §4 et ne sert pas à conclure : il dit de quoi la statistique scellée est faite.

**Question posée.** `D` est-il un coût **par symbole** (la chute de la blague est moins prévisible que sa neutralisation, symbole à symbole) ou une **longueur** (elle compte plus de symboles) ?

**Test.** Pour chaque paire, diviser chaque coût par son nombre de transitions de chute et recalculer l'écart (`D` par symbole) ; corréler `D` avec la différence de longueur des chutes ; recompter les variantes dont chaque symbole coûte exactement `log2 K`, c'est-à-dire celles que le modèle n'a pas apprises.

| grandeur | mots | caractères |
|---|---|---|
| `log2 K` (coût d'un symbole inconnu) | `8,585` bits | `5,728` bits |
| coût par symbole de chute, médiane (`humour` / `unfun` / `ctrl_edit`) | `8,5850` / `8,5850` / `8,5850` | `5,4033` / `5,3352` / `5,3512` |
| variantes (`humour`, `unfun`) dont chaque symbole coûte exactement `log2 K` | `33` sur `60` | `0` sur `60` |
| longueur `unfun − humour`, médiane | `−1` (7 plus longues, 16 plus courtes, 7 de même longueur) | `−2` (12 plus longues, 17 plus courtes, 1 de même longueur) |
| Pearson(`D`, longueur `unfun − humour`) | `+1,000` | `+0,996` |
| `D` par symbole, médiane | `+0,0000` bit | `−0,0468` bit |
| intervalle de bootstrap de cette médiane | `[−0,0000 ; +0,0000]` | `[−0,0784 ; +0,0023]` |
| `D` par symbole : positifs / négatifs / nuls | `6` / `10` / `14` | `10` / `20` / `0` |
| test des signes, unilatéral | `p = 0,2272` | `p = 0,0494` |
| permutation appariée sur la moyenne, par symbole | `p = 0,4014` | `p = 0,1460` |
| `D − D_ctrl` par symbole, médiane | `+0,0000` bit | `−0,0086` bit, intervalle `[−0,0882 ; +0,1545]` |

**Lecture.**

1. **À l'échelle du mot, `D` est une longueur.** Sur 33 variantes sur 60, chaque mot de la chute est inconnu de son contexte : il coûte exactement `log2 K`, et le code ne dit de la chute que son nombre de mots. La corrélation de `D` avec la longueur vaut `+1,000` ; par symbole, `D` est nul pour 14 paires et sa médiane vaut `0,0000` bit.
2. **À l'échelle du caractère, le même mélange.** La corrélation vaut `+0,996`. Par symbole, `D` vaut `−0,0468` bit en médiane : le test des signes passe (`p = 0,0494`), la permutation non (`p = 0,1460`), et l'intervalle contient `0`. Rien d'établi.
3. **H4 ne survit pas au retrait de la longueur.** L'écart à la réécriture de contrôle, par symbole, vaut `−0,0086` bit, dans un intervalle `[−0,0882 ; +0,1545]` qui contient `0`.
4. **La découpe par mécanisme non plus.** Par symbole, en caractères, les trois mécanismes donnent `−0,0161` bit (jeux de mots), `−0,0408` (topical) et `−0,0233` (social), chacun dans un intervalle qui contient `0`. L'opposition de signe lue sur le coût total suit la longueur : `+3`, `−6` et `−8` caractères.

**Statut du résultat : non concluant.** L'instrument n'est pas cassé : les contrôles exacts tiennent, et le témoin positif voit une régularité à longueur égale (`6,58` bits contre `10,23`). Mais sur ce corpus, la statistique pré-enregistrée mesure d'abord la longueur de la chute neutralisée, pas sa prévisibilité. Au niveau de surface, le carnet **ne confirme pas** la phrase de Schmidhuber et **ne la réfute pas**.

**Requalification du 2026-12-07 (post-scellement ; seuils, hypothèses et mesures inchangés).** Le verdict se lit désormais **« instrument sans puissance pour la thèse »** : ce n'est pas la phrase de Schmidhuber qui est en cause, c'est l'instrument qui ne peut pas la voir. Trois raisons, toutes déjà dans les mesures ci-dessus. (1) Les critères de H1 et H3 portent sur une statistique qui compte des symboles — la corrélation `+1,000` (mots) et `+0,996` (caractères) avec la différence de longueur le dit — donc les « réfutations » ne touchent que le critère scellé, pas la thèse. (2) La description que la théorie demande est celle de **l'observateur**, et l'observateur a un savoir du monde que le code n'a pas : un code appris sur le setup seul ne sait ni les dates des deux fêtes, ni que `Oct`/`Dec` sont des abréviations, ni ce qu'est une base de numération. (3) La théorie sépare la **compression** (le gain de régularité) de la **compressibilité** (la brièveté), et la mesure de longueur confond les deux. Le carnet porte la même requalification dans son verdict et une section « 11 bis » qui déplie, sur la paire d'exemple, les six savoirs nécessaires. Les seuils `SEUIL_P4` et la table de verdict restent ceux du sceau ; seule la lecture du verdict est datée ici.

**Une erreur de signe, corrigée.** Le carnet affichait `G` par l'appel `hindsight_differential(lignes, "unfun")`, soit `gain(unfun) − gain(humour)` : la convention inverse de celle du §4. La valeur affichée était `−0,25` bit ; dans la convention du protocole, elle vaut `+0,25` bit. Le verdict de H3 (`G ≥ 0` dans l'une des deux tokenisations) ne dépendait pas du sens. L'appel est désormais `hindsight_differential(lignes, "humour", "unfun")`, et un test du module garde cette convention.

**Ce qu'un prochain protocole doit hériter.**

- **Tester un écart de bits contre la longueur d'abord.** Corréler avec la différence de longueur, puis lire par symbole, avant toute lecture sémantique : un différentiel de coût code d'abord un nombre de symboles.
- **Un corpus à longueur contrôlée.** Apparier les variantes à longueur égale, ou stratifier sur la longueur : le `ctrl_edit` du banc garantit une taille comparable, pas une égalité.
- **Un code qui connaît la langue.** Le niveau visé par la phrase de Schmidhuber est sémantique (le double sens d'un jeu de mots). Il demande le coût d'une chute sous un modèle de langue pré-entraîné, dont il faudra établir qu'il n'a pas vu la blague. Les carnets sur activations (ICT-35b, ICT-35d) en sont le proche voisin, pas l'équivalent.

---

Protocole consommé par : `MyIA.AI.Notebooks/IIT/ICT-Series/ICT-35e-HumorCompression-Python.ipynb`.
Organe : `ict/humor_compression.py` (nouveau, premier consommateur = ce carnet).

Cadre conceptuel de l'humour posé après ce protocole, et avant toute nouvelle mesure : [`humour-cadre-conceptuel.md`](humour-cadre-conceptuel.md).
