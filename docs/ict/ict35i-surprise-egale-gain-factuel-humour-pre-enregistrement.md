# ICT-35i — surprise appariée et gain factuel selon la taille

**Statut :** protocole proposé avant toute mesure du terrain #35130 ; aucun résultat n’est rapporté ici. Les cas cachés ne sont pas encore choisis et aucun modèle n’est interrogé dans le cadre de cette fiche.
**Issue :** [#35130](https://github.com/jsboige/CoursIA/issues/35130), terrain 1 ; articulation avec [#20301](https://github.com/jsboige/CoursIA/issues/20301) et le protocole de tailles [#20299](https://github.com/jsboige/CoursIA/issues/20299).
**Échéance de la fiche :** 2027-01-04. Les paramètres et l’empreinte des cas seront gelés avant la mesure de B.
**Révision 2 (2026-12-29) :** réponse à la revue du coordinateur sur la PR [#35529](https://github.com/jsboige/CoursIA/pull/35529) — lecteurs-modèles en aveugle au lieu de lecteurs humains, paires originales écrites par la lane des cas cachés, addendum HumorDB daté, témoin « A seul » calculé par modèle du contraste, règle d’indépendance lexicale de l’annotation `F_i`. La révision 1 (`a2cdc753c0`) reste dans l’historique de la PR.
**Révision 3 (2026-12-30) :** réponse au commentaire du coordinateur du 30/12 sur l’issue [#35130](https://github.com/jsboige/CoursIA/issues/35130) — les quatre témoins reçoivent leur définition opératoire (§10.1), le verdict positif exige en outre des conditions nettes sous redistribution et un critère de bruit des deux ordres (§10.2, §10.3), le verdict « accord de marge » est ajouté (§10.5), l’instrument et la table de jeux fabriqués sont joints (§10.6, §11). La règle primaire publiée à la révision 2 garde ses comptes ; la révision 3 dit comment ses conditions s’appliquent. Aucune mesure réelle n’est rapportée.

## 1. Question et portée

À surprise de chute comparable, le classement de deux variantes humoristiques par le gain factuel `G` change-t-il entre les tailles 0,8B et 35B-A3B, et le classement du grand modèle rejoint-il plus souvent celui de **lecteurs-modèles** en aveugle ? Les tailles intermédiaires prévues sont 2B, 4B et 9B. Elles décrivent une échelle, mais le contraste confirmatoire est fixé d’avance entre 0,8B et 35B-A3B.

La question porte sur un jugement de textes anglais. Elle ne démontre ni une théorie générale de l’humour, ni une chronologie de développement humain, ni une propriété de toutes les familles de modèles. Elle prolonge le cadre conceptuel de l’humour : la surprise textuelle n’est pas à elle seule une résolution, et une préférence exprimée par un lecteur-modèle est une observation relationnelle, pas une propriété calculée par le modèle évalué. La conclusion porte sur un **accord entre modèles** — les lecteurs-modèles d’une part, les modèles évalués par `G` d’autre part —, jamais sur la drôlerie pour des gens.

Cette fiche prolonge ICT-35h sans répéter son expérience : ICT-35h applique `G` à un seul observateur, Qwen3-0.6B, sur les 30 paires canoniques et sans observation indépendante. Ici, les cas cachés sont nouveaux, les modèles sont comparés selon la taille et la validation externe vient de lecteurs-modèles aveugles. Le présent protocole réutilise la définition de `G` et l’organe `ict/humor_subjective_compression.py` ; il ne crée pas un second score de compression.

## 2. Ce que les corpus apportent — et n’apportent pas

- **Paires originales.** Les cas cachés sont des paires de chutes **originales, écrites pour l’épreuve** par la lane des cas cachés (`myia-po-2023:CoursIA-2`, §5) : les droits sont clairs, et aucun corpus tiers n’est requis. **ColBERT n’est plus la matière** : son étiquette binaire humour / non-humour ne constitue pas une note de drôlerie et il n’offre pas de mise en place à deux chutes (la divergence de licences CC BY 4.0 / CC BY 2.0 relevée en révision 1 reste consignée dans l’historique de la PR).
- **HumorDB** contient des jugements humains par paire — classification binaire, note de drôlerie et comparaisons —, sur des **images originales et modifiées** (carte officielle du dépôt : CC BY 4.0). Le bras humain passe par HumorDB, dans l’addendum daté ci-dessous, avant le gel du 07/01.

**Conséquence pré-enregistrée :** les annotations de HumorDB portent sur des images, pas sur des textes ; les modèles évalués ne lisent pas d’images (addendum). Il n’y a donc **aucune confirmation humaine sur texte cette fois** : l’observation indépendante est celle de **lecteurs-modèles en aveugle** (§4), et la conclusion porte sur un accord entre modèles. Aucune note existante de ColBERT n’est renommée « annotation humaine » ; les jugements de HumorDB ne sont pas réutilisés comme annotations textuelles.

### Addendum daté — bras humain HumorDB (2026-12-29, avant le gel du 07/01)

Repris du commentaire de la lane des cas cachés sur la PR [#35529](https://github.com/jsboige/CoursIA/pull/35529) (29/12/2026, après relecture du coordinateur). Vérifié aux identifiants du rapport d’échelle sur `main` (`MyIA.AI.Notebooks/IIT/ICT-Series/ict/results/humor_llm_chain_scales_20299.md` et `.json`) : les tailles évaluées sont `qwen3.5-0.8b` et `qwen3.6-35b-a3b`, variantes **texte** de la famille Qwen3.5/Qwen3.6, sans suffixe vision (`-VL`). **Aucune des deux ne lit d’images.** Le bras humain HumorDB porte des annotations sur des images, pas sur du texte : rien à transposer, et **aucune confirmation humaine cette fois** sur le texte. `G` s’écrit donc exactement comme posé à la section B, sans changement de formule : gain de compression teacher-forced, en bits, de l’annotation factuelle `F_i` après la chute par rapport au setup seul, calculé par l’organe `ict/humor_subjective_compression.py` pour chaque identifiant de modèle. Les deux bras d’une paire partagent la même `F_i` ; les paires sont du texte, il n’y a pas de voie image à écrire pour `G`. Cet addendum ne modifie pas la formule ; il constate l’identité texte des modèles et l’absence de confirmation humaine sur texte avant le gel.

## 3. Instruments A et B

### A — apparier la surprise

Pour le modèle `m`, un setup `c` et une continuation `y`, la surprise moyenne de chute est `S_m(y | c) = -mean(log P_m(token_i | c, tokens précédents))`, en nat par token. Le calcul est teacher-forced ; le tokenizer et la normalisation sont fixes par modèle. A compare les deux continuations à l’intérieur du même modèle 0,8B, jamais entre tokenizers de tailles différentes.

Chaque cas caché est une paire de continuations alternatives partageant le même setup et la même annotation factuelle. Les paires sont retenues par l’équipe indépendante à partir du modèle 0,8B : les continuations doivent différer d’au plus **0,05 nat par token** en surprise de chute selon A. Cette tolérance est fixée ici, pas ajustée aux résultats. La lane des cas cachés écrit **plus de 36 paires**, puisque l’appariement en éliminera. Il faut au moins **36 paires** admissibles ; si le pool n’en fournit pas, le critère n’est pas abaissé et la fiche de résultats conclut que le terrain n’a pas fourni le nombre pré-enregistré.

L’appariement est fait au 0,8B seulement : pour le 35B-A3B, deux chutes appariées au 0,8B peuvent avoir des surprises différentes, et `G` y serait confondu avec la surprise. C’est pourquoi le témoin « A seul » est calculé **pour chacun des deux modèles du contraste** (§6).

### B — classer le gain factuel de l’observateur

Pour chaque paire `i`, le setup `c_i`, la continuation `y` et l’annotation factuelle fixe `F_i`, l’organe ICT-35h calcule :

`G_{m,i}(y) = L_m(F_i | c_i) − L_m(F_i | c_i + y)`.

`L` est le coût teacher-forced des tokens de l’annotation, en bits, avec le format de contexte fixé par l’organe. `G > 0` signifie que, pour cet observateur, la continuation rend cette même annotation factuelle plus courte à décrire que le setup seul. Pour les deux continuations d’une paire, le classement B est le signe de `ΔG_{m,i} = G_{m,i}(y_1) − G_{m,i}(y_2)` ; une valeur nulle est une égalité. L’annotation `F_i` est identique dans les deux bras, comme dans ICT-35h, afin que sa longueur ne fabrique pas leur différence.

**Indépendance lexicale de `F_i` (correction B).** L’annotation `F_i` est écrite par la lane des cas cachés ; elle **ne partage aucun mot plein, après normalisation, avec l’une ou l’autre chute**. La règle est contrôlée **par un script, paire par paire, avant tout score** : une paire dont `F_i` partage un mot plein avec une chute est écartée avant la mesure, et son écart est consigné. Sans cette règle, `G` favoriserait la chute dont `F_i` recopie un mot.

Le modèle classe `y_1` devant `y_2` si `ΔG > 0`, et inversement si `ΔG < 0`. Il n’y a ni prompt de préférence libre ni explication générée. Le protocole est donc un test de l’accord entre un classement par gain factuel et la préférence de lecteurs-modèles, pas une prétention que `G` mesure directement le rire ou le plaisir.

L’organe actuel est figé sur `Qwen/Qwen3-0.6B` et le banc canonique de 30 paires. Avant tout score confirmatoire, son extension doit accepter les cas cachés et chaque identifiant de modèle/révision sans changer la formule de `G`; les tests doivent prouver que le comportement ICT-35h reste inchangé pour son usage scellé. L’extension et les tests seront gelés avant toute inférence sur les cas cachés. Une taille indisponible sera déclarée manquante, jamais remplacée silencieusement par une autre.

## 4. Observation indépendante — lecteurs-modèles en aveugle

Au moins **deux familles de lecteurs-modèles** évaluent les paires en aveugle — sans nom des modèles évalués, score, provenance de sélection ni taille —, selon la règle commune de #35130 : **au moins une famille n’est pas celle des modèles évalués**, et Qwen en local en fait partie. L’ordre des deux chutes est tiré au hasard et **chaque paire est lue dans les deux ordres**. Chaque lecteur choisit la continuation la plus drôle ou « égalité / impossible à décider », puis indique séparément si le sens de chaque chute lui paraît compris. La majorité stricte des lecteurs forme l’observation de **préférence de lecteurs-modèles** ; sans majorité, la paire est indécise et compte comme échec pour la prédiction, sans exclusion après coup. Les résultats sont donnés **famille par famille** ; les réponses de compréhension restent un résultat secondaire descriptif. Partout où la révision 1 écrivait « préférence humaine » ou « observation humaine », la présente révision écrit « préférence de lecteurs-modèles ».

Cette observation est indépendante de B : les lecteurs-modèles ne voient pas les réponses des modèles évalués et ne produisent pas les annotations factuelles `F_i`. Les annotations factuelles sont figées avant les scores et ne sont pas des étiquettes de drôlerie. Aucune note existante de ColBERT ne sera renommée « annotation » ; les jugements de HumorDB ne seront pas réutilisés comme annotations textuelles.

## 5. Cas cachés et intégrité du protocole

Après gel et relecture de cette fiche, la lane des cas cachés, **`myia-po-2023:CoursIA-2`**, qui n’a écrit ni A ni B, écrit les paires originales et les annotations factuelles. Elle tient le registre des exclusions et vérifie l’appariement A avec le modèle 0,8B, sans ouvrir de score B. Elle écrit l’annotation `F_i` de chaque paire et applique la règle d’indépendance lexicale de la section 3 (`F_i` ne partage aucun mot plein avec l’une ou l’autre chute, contrôle par script paire par paire avant tout score). Les 30 paires canoniques et annotations d’ICT-35h, les items de calibration ou d’essai, et tout item déjà utilisé pour régler un prompt, un seuil ou un instrument sont exclus du jeu caché. Les paires confirmatoires doivent être disjointes de ces matériaux.

Avant la mesure confirmatoire, la lane publie le SHA-256 du manifeste des identifiants, setups, continuations normalisées, annotations factuelles et paires, ainsi que la règle de normalisation ; les textes eux-mêmes restent hors du dépôt si leur redistribution n’est pas explicitement autorisée. Si l’indépendance, les droits ou la disjonction ne peuvent pas être établis, le jeu ne compte pas comme confirmation et le rapport le dit.

## 6. Témoins obligatoires

1. **A seul, par modèle du contraste :** classement par surprise A, sans jugement B, calculé **avec chacun des deux modèles du contraste** — 0,8B et 35B-A3B ensemble ; le 35B-A3B doit battre **son propre** témoin A. Il vérifie qu’un écart résiduel de surprise n’explique pas l’accord avec les lecteurs-modèles.
2. **B aux étiquettes redistribuées :** permutation des préférences des lecteurs-modèles entre paires, préservant leur distribution mais détruisant leur correspondance avec les textes.
3. **Mots seuls :** baseline lexicale fixée avant mesure (recouvrement de contenu après normalisation), sans modèle de langue ni explication sémantique.
4. **Deux ordres du même cas :** chaque paire est lue dans les deux ordres par les lecteurs-modèles ; l’écart entre ordres estime le bruit de l’observation sans changer les textes.

Aucun témoin ne peut être retiré après lecture des résultats. Les scores et cas de chaque témoin sont conservés dans le même rapport que l’analyse principale. Révision 3 : la définition opératoire de chaque témoin, telle que l’instrument la calcule, est au §10.1.

## 7. Prédiction, seuil et réfutation

**Prédiction primaire :** parmi les 36 paires cachées appariées par A, le classement `G` du modèle 35B-A3B sera d’accord avec la préférence majoritaire des lecteurs-modèles sur au moins **24 paires**, et sur au moins **8 paires de plus** que le modèle 0,8B. Les égalités du modèle ou des lecteurs et les cas indécis ne sont pas des accords. Le seuil de 24/36 est un seuil de décision fixé avant les données, testé contre le hasard par un test binomial unilatéral exact à `α = 0,05` (`P[X ≥ 24 | n=36, p=0,5] = 0,0326226676`) ; aucun seuil ne sera révisé après coup.

Le modèle 35B-A3B doit en outre dépasser chacun des quatre témoins sur le même critère d’accord avec les lecteurs-modèles, et battre son propre témoin A seul (§6.1). Si la règle primaire ou une comparaison aux témoins échoue, la prédiction n’est pas confirmée. Si les cas cachés admissibles sont moins de 36, si les droits ne sont pas établis, si l’accord entre lecteurs-modèles est insuffisant pour départager les cas, ou si une taille obligatoire manque, le résultat est **non concluant** selon la cause précise ; aucun changement de seuil ou remplacement d’items après ouverture n’est permis.

Révision 3 (§10) : la règle primaire ci-dessus garde ses comptes comme résultat principal ; le verdict positif exige en outre les conditions nettes sous redistribution (§10.2) et le critère de bruit des deux ordres (§10.3), et un échec des seules conditions nettes rend un verdict **accord de marge**, jamais un succès.

Les tailles 2B, 4B et 9B servent à décrire où les inversions du classement `G` apparaissent et si la tendance est monotone. Ces lectures sont secondaires : elles ne sauvent pas un échec du contraste primaire. **La taille 9B est déclarée manquante si elle l’est encore à la mesure** ; une taille absente est nommée avec sa raison, conformément à #20299.

## 8. Ce qui réfuterait l’idée

L’idée que le gain factuel `G` rejoint mieux la préférence des lecteurs-modèles à grande taille, après contrôle de la surprise, n’est pas soutenue si le 35B-A3B ne franchit pas le seuil, ne surpasse pas le 0,8B de l’ampleur fixée, ou ne bat pas un témoin. Une inversion de classement seule n’est pas une confirmation : elle doit aller dans le sens de la préférence indépendante des lecteurs-modèles. La fiche de résultats rapporte aussi les échecs, les égalités, les cas exclus et les tailles non disponibles.

## 9. Limites et sources

- Les textes cachés sont des paires originales en anglais écrites pour l’épreuve ; les conclusions ne s’étendent pas au français ni à l’ensemble des genres d’humour.
- Les lecteurs-modèles ne sont pas des gens : la conclusion porte sur un accord entre modèles, pas sur la drôlerie pour un public. Les lecteurs-modèles peuvent partager des biais d’entraînement avec les modèles évalués — d’où une famille au moins hors des modèles évalués et un résultat donné famille par famille.
- HumorDB apporte des jugements humains par paire, mais sur des images, et les modèles évalués sont des variantes texte sans lecture d’images (addendum) : aucune confirmation humaine sur texte n’est disponible cette fois.
- `G` mesure une baisse du coût d’une annotation factuelle pour un observateur de langue ; ce n’est ni la préférence d’un lecteur-modèle, ni une mesure directe de drôlerie, de plaisir ou de rire.
- La comparaison de tailles confond potentiellement taille, entraînement, tokenizer et données de pré-entraînement. Les modèles seront de la gamme annoncée par #20299 ; les identifiants et révisions exactes seront gelés dans l’addendum. Une différence ne sera attribuée à la taille seule que si les modèles sont de la même famille et que le protocole le permet ; sinon, elle sera décrite comme un contraste entre modèles.
- L’annotation factuelle `F_i` est écrite par la lane des cas cachés ; elle peut porter un biais d’interprétation. Son indépendance lexicale vis-à-vis des deux chutes est contrôlée par script avant tout score, mais elle reste l’annotation d’un seul rédacteur, distincte de l’observation de préférence.

Sources de structure et de droits consultées : [HumorDB sur Hugging Face](https://huggingface.co/datasets/kreimanlab/HumorDB) · [rapport d’échelle humour sur `main`](../../MyIA.AI.Notebooks/IIT/ICT-Series/ict/results/humor_llm_chain_scales_20299.md) · [organe de gain factuel ICT-35h](../../MyIA.AI.Notebooks/IIT/ICT-Series/ict/humor_subjective_compression.py) · [cadre conceptuel de l’humour](humour-cadre-conceptuel.md) · [pré-enregistrement ICT-35e](ict35e-compression-humour-pre-enregistrement.md) · [pré-enregistrement ICT-35h](ict35h-compression-humour-subjective-pre-enregistrement.md).

## 10. Arbre de décision — révision 3, application opératoire

La révision 2 disait « dépasser chacun des quatre témoins » sans dire comment l’écart se calcule. Une relecture du coordinateur (commentaire du 30/12 sur l’issue) a montré, sur le terrain voisin, qu’un tel compte peut sortir positif quand la différence existe déjà avant l’appariement, ou quand le lecteur répond au hasard une seconde fois. Les paragraphes suivants fixent la lecture opératoire ; l’instrument `ict/humor_surprise_matched_gain.py` (§11) l’applique telle quelle.

### 10.1 Les quatre témoins, tels que l’instrument les calcule

| Témoin (§6) | Ce que l’instrument calcule | Entrée dans le verdict |
|---|---|---|
| 1. A seul, par modèle du contraste | `surprise_seule` : classement par surprise A, pour 0,8B et pour 35B-A3B | le 35B-A3B doit dépasser **son propre** A seul : compte brut, et dépassement net contre cette référence (§10.2) |
| 2. B aux étiquettes redistribuées | 10 000 permutations des préférences des lecteurs-modèles entre paires (graine 35130), la distribution des préférences étant conservée | le compte du 35B-A3B doit dépasser le 95ᵉ centile des 10 000 tirages (§10.2) ; la lecture littérale « dépasser le premier tirage » reste dans `regle_primaire`, mais ne suffit pas |
| 3. Mots seuls | `mots_seuls` : baseline lexicale fixée avant mesure | compte brut, et dépassement net contre cette référence (§10.2) |
| 4. Deux ordres du même cas | écart entre les majorités de l’ordre 1 et de l’ordre 2, paire par paire | critère de bruit (§10.3) : au-delà de son propre 95ᵉ centile, le résultat est **non concluant** |

Le témoin 4 ne se compare pas à un compte d’accord : il estime le bruit de l’observation. La lecture littérale « le compte du 35B-A3B dépasse l’accord entre les deux ordres » est calculée et rendue par l’instrument (`bruit_ordres`), mais elle est sans force : dès que l’accord entre ordres est sous 24 paires, elle est vraie par construction.

### 10.2 Conditions nettes sous redistribution

Pour chaque dépassement, la valeur observée est comparée au 95ᵉ centile de la même quantité obtenue sur les 10 000 redistributions des préférences entre paires (graine 35130) ; l’écart doit être strictement supérieur. Les quatre conditions nettes sont :

1. **étiquettes redistribuées** : le compte du 35B-A3B dépasse le 95ᵉ centile de son compte sous étiquettes redistribuées ;
2. **écart entre tailles** : le compte du 35B-A3B moins celui du 0,8B dépasse le 95ᵉ centile du même écart sous étiquettes redistribuées ;
3. **surprise seule** : le compte du 35B-A3B moins celui de son témoin A seul dépasse le 95ᵉ centile du même écart sous étiquettes redistribuées ;
4. **mots seuls** : le compte du 35B-A3B moins celui des mots seuls dépasse le 95ᵉ centile du même écart sous étiquettes redistribuées.

Les quatre conditions lisent le même tirage de 10 000 permutations — un seul espace de redistribution : leurs centiles ne sont pas quatre tirages indépendants.

### 10.3 Critère de bruit des deux ordres

Pour chaque paire, la majorité stricte des lectures des deux ordres mises en commun donne la préférence ; séparément, la majorité de l’ordre 1 et celle de l’ordre 2 donnent `p_1` et `p_2`. L’écart entre ordres est la part des paires où `p_1 ≠ p_2` (y compris quand un ordre reste sans majorité). Le critère : cet écart observé ne doit pas dépasser le 95ᵉ centile du même écart obtenu en mettant en commun les lectures de la paire puis en y tirant au hasard, 10 000 fois (graine 35130), le même nombre de lectures d’ordre 1 et d’ordre 2. Au-delà, l’observation est trop bruitée : **non concluant**, jamais réfuté.

### 10.4 Règle primaire — inchangée dans ses comptes

La règle publiée à la révision 2 est appliquée telle quelle comme règle primaire (`regle_primaire`) et reste le résultat principal :

- compte d’accord du 35B-A3B au moins égal au seuil exact à α = 0,05 : 24 sur 36, où `seuil(n)` est le plus petit `k` tel que `P[X ≥ k | n, p = 0,5] ≤ 0,05` ;
- compte du 35B-A3B moins compte du 0,8B au moins 8 ;
- compte du 35B-A3B strictement supérieur au compte du témoin redistribué au premier tirage, au compte de son A seul et au compte des mots seuls.

### 10.5 L’arbre de décision, dans l’ordre fixé dans `analyser`

1. moins de 36 paires admises → **non concluant** (jamais réfuté) ;
2. écart entre ordres au-delà de son 95ᵉ centile → **non concluant** ;
3. règle primaire en échec (compte sous le seuil, écart sous 8, ou l’un des trois dépassements bruts manquant) → **réfuté** ;
4. règle primaire passée mais au moins une condition nette en échec → **accord de marge** : l’écart existe dans les comptes mais ne dépasse pas ce que la redistribution produit par hasard ; il est déjà présent avant l’appariement. Ce verdict n’est jamais un succès ;
5. sinon → **accord à grande taille** : la prédiction est confirmée sur ces cas et ces lecteurs.

Le minimum de paires et le sort des cas manquants étaient déjà fixés (§3, §4, §7) : une paire hors de la tolérance d’appariement est écartée avant tout score, une paire sans majorité stricte des lecteurs-modèles compte comme échec et n’est jamais retirée, et moins de 36 paires admises donnent **non concluant**.

### 10.6 Jeux fabriqués — simulation sans modèle

Les jeux ci-dessous sont **fabriqués** : aucune lecture réelle, aucun modèle interrogé. Chaque essai tire 36 paires, les lectures de chaque lecteur selon les taux indiqués et les classements des instruments avec leurs marges, puis passe le cas dans `analyser` (10 000 redistributions, graine 35130 ; graine des tirages 20261230). Un juge à `(s, c, m)` suit l’étiquette de contenu de la paire avec la probabilité `s`, la contredit avec la probabilité `c`, sinon choisit `y1` avec la probabilité `m` : `(0, 0, 0,5)` est le hasard, `(0, 0, m)` une marge sans correspondance, `(0,80, 0, 0,5)` un accord de 90 % avec le contenu. Les taux supposent des lectures indépendantes : ils sont plutôt optimistes. Ces jeux ont motivé la correction ; ils n’entrent pas dans la prédiction pré-enregistrée.

**8 lectures par paire (4 lecteurs, deux ordres), 200 essais par jeu.**

| Jeu fabriqué | R0 | R0 + témoin 4 littéral | R0 + conditions nettes | R0 + bruit des ordres | Positif révisé | Accord de marge | Non concluant | Réfuté |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| rien | 0 | 0 | 0 | 0 | 0 | 0 | 9 | 191 |
| écart au départ seul, moyen (lecteurs marge 0,70 ; grand 0,75 ; petit 0,30) | 36 | 36 | 1 | 36 | 1 | 35 | 2 | 162 |
| écart au départ seul, moyen, petit sans marge (0,70 ; 0,75 ; 0,50) | 22 | 22 | 1 | 22 | 1 | 21 | 8 | 170 |
| écart au départ seul, fort (0,80 ; 0,85 ; 0,15) | 38 | 37 | 0 | 38 | 0 | 38 | 3 | 159 |
| idem, fort, témoin A seul du grand de même marge (0,85) | 16 | 16 | 1 | 15 | 1 | 14 | 5 | 180 |
| seconde réponse au hasard, rien au premier ordre | 0 | 0 | 0 | 0 | 0 | 0 | 9 | 191 |
| seconde réponse au hasard, écart au départ au premier ordre (0,80 ; 0,85 ; 0,15) | 39 | 39 | 0 | 25 | 0 | 25 | 82 | 93 |
| seconde réponse au hasard, effet vrai au premier ordre (0,90 contre 0,20) | 182 | 182 | 163 | 24 | 20 | 4 | 174 | 2 |
| effet vrai, net (0,90 contre 0,20) | 200 | 84 | 193 | 195 | 188 | 7 | 5 | 0 |
| effet vrai, moyen (0,80 contre 0,20) | 186 | 143 | 130 | 177 | 124 | 53 | 9 | 14 |
| effet vrai, départs inégaux (lecteurs 0,90 marge 0,80 ; grand idem ; petit 0,20 marge 0,30) | 200 | 99 | 190 | 196 | 186 | 10 | 4 | 0 |

**Lecture (8 lectures).** Sous la règle publiée (R0), les jeux où l’écart existe au départ sortent positifs dans 16 à 38 essais sur 200 (8 à 19 %) et le jeu « seconde réponse au hasard, écart au départ au premier ordre » dans 39 sur 200 (19,5 %) : la fiche publiée ne protégeait pas son verdict positif, la correction est donc nécessaire. La lecture littérale du témoin 4 (le compte dépasse l’accord entre les deux ordres) est quasi toujours vraie sur les jeux à effet vrai (84 à 143 sur 200) et ne protège rien. Les conditions nettes seules ramènent les jeux de marge à 0 ou 1 sur 200, mais laissent passer 163 sur 200 le jeu « seconde réponse au hasard, effet vrai au premier ordre » ; le critère de bruit seul ramène ce dernier à 24 sur 200, mais laisse passer les jeux de marge (16 à 38 sur 200). Il faut les deux. La règle révisée rend 0 ou 1 positif sur 200 sur tous les jeux de marge (14 à 38 verdicts « accord de marge », jamais un succès), 0 sur 200 sur « seconde réponse au hasard, écart au départ au premier ordre » (25 accords de marge, 82 non concluants) et 20 sur 200 sur « seconde réponse au hasard, effet vrai au premier ordre » (174 non concluants) ; sur les jeux à effet vrai, elle rend 188 sur 200 (effet net), 124 sur 200 (effet moyen) et 186 sur 200 (départs inégaux).

**16 lectures par paire (8 lecteurs, deux ordres), 200 essais par jeu.**

| Jeu fabriqué | R0 | R0 + témoin 4 littéral | R0 + conditions nettes | R0 + bruit des ordres | Positif révisé | Accord de marge | Non concluant | Réfuté |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| rien | 1 | 1 | 0 | 1 | 0 | 1 | 6 | 193 |
| écart au départ seul, moyen (lecteurs marge 0,70 ; grand 0,75 ; petit 0,30) | 49 | 39 | 0 | 48 | 0 | 48 | 5 | 147 |
| écart au départ seul, moyen, petit sans marge (0,70 ; 0,75 ; 0,50) | 33 | 29 | 0 | 32 | 0 | 32 | 7 | 161 |
| écart au départ seul, fort (0,80 ; 0,85 ; 0,15) | 7 | 1 | 0 | 7 | 0 | 7 | 7 | 186 |
| idem, fort, témoin A seul du grand de même marge (0,85) | 4 | 2 | 0 | 3 | 0 | 3 | 10 | 187 |
| seconde réponse au hasard, rien au premier ordre | 0 | 0 | 0 | 0 | 0 | 0 | 7 | 193 |
| seconde réponse au hasard, écart au départ au premier ordre (0,80 ; 0,85 ; 0,15) | 56 | 56 | 0 | 8 | 0 | 8 | 172 | 20 |
| seconde réponse au hasard, effet vrai au premier ordre (0,90 contre 0,20) | 200 | 200 | 185 | 0 | 0 | 0 | 200 | 0 |
| effet vrai, net (0,90 contre 0,20) | 200 | 3 | 192 | 199 | 191 | 8 | 1 | 0 |
| effet vrai, moyen (0,80 contre 0,20) | 192 | 15 | 133 | 185 | 131 | 54 | 8 | 7 |
| effet vrai, départs inégaux (lecteurs 0,90 marge 0,80 ; grand idem ; petit 0,20 marge 0,30) | 200 | 9 | 193 | 197 | 190 | 7 | 3 | 0 |

**Lecture (16 lectures) et comparaison.** Sous R0, les jeux de marge sortent positifs dans 4 à 49 essais sur 200 (2 à 24,5 %), « seconde réponse au hasard, écart au départ au premier ordre » dans 56 sur 200 (28 %) et « seconde réponse au hasard, effet vrai au premier ordre » dans 200 sur 200 ; la règle révisée rend 0 positif sur 200 sur tous ces jeux (3 à 48 verdicts « accord de marge » ; 172 et 200 non concluants sur les deux jeux à seconde réponse au hasard), et sur les jeux à effet vrai 191 sur 200 (effet net), 131 sur 200 (effet moyen), 190 sur 200 (départs inégaux). Passer de 8 à 16 lectures ajoute 3 à 7 essais positifs sur 200 sur les effets vrais (124 vers 131 sur l’effet moyen ; 188 vers 191 sur l’effet net ; 186 vers 190 sur les départs inégaux) sans rouvrir les jeux fabriqués : le gain de puissance est faible. La fiche ne fixe pas le nombre de lecteurs (§4 fixe au moins deux familles et les deux ordres pour chaque lecteur) ; la révision 3 ne le fixe pas davantage et constate qu’à 8 lectures comme à 16, un effet moyen n’est reconnu que dans deux cas sur trois environ.

## 11. Instrument

```text
analyser(cas, n_reechantillons=10_000, graine=35130)
  cas : une entrée par paire admise
    paire, lectures [{lecteur, famille, ordre 1|2, choix y1|y2|egal}],
    gain_factuel {0.8b, 35b-a3b}, surprise_seule {0.8b, 35b-a3b}, mots_seuls
```

Le module `ict/humor_surprise_matched_gain.py` ne calcule ni `G` ni les scores : il prend les classements de chaque instrument (`gain_factuel`, `surprise_seule`, `mots_seuls`) et les lectures des lecteurs-modèles, puis rend `regle_primaire`, `conditions_nettes`, `bruit_ordres`, `accords` et `verdict` (`NON_CONCLUANT`, `REFUTE`, `ACCORD_DE_MARGE`, `ACCORD_A_GRANDE_TAILLE`). La préférence d’une paire est la majorité stricte de toutes ses lectures, les deux ordres mis en commun ; une égalité du modèle, une égalité des lecteurs ou l’absence de majorité n’est jamais un accord. Les tests tournent sans modèle ni réseau ; en local :

```bash
python -m pytest ict/tests/test_humor_surprise_matched_gain.py   # depuis ICT-Series
```
