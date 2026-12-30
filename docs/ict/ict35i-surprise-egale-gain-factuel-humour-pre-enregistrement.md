# ICT-35i — surprise appariée et gain factuel selon la taille

**Statut :** protocole proposé avant toute mesure du terrain #35130 ; aucun résultat n’est rapporté ici. Les cas cachés ne sont pas encore choisis et aucun modèle n’est interrogé dans le cadre de cette fiche.
**Issue :** [#35130](https://github.com/jsboige/CoursIA/issues/35130), terrain 1 ; articulation avec [#20301](https://github.com/jsboige/CoursIA/issues/20301) et le protocole de tailles [#20299](https://github.com/jsboige/CoursIA/issues/20299).
**Échéance de la fiche :** 2027-01-04. Les paramètres et l’empreinte des cas seront gelés avant la mesure de B.
**Révision 2 (2026-12-29) :** réponse à la revue du coordinateur sur la PR [#35529](https://github.com/jsboige/CoursIA/pull/35529) — lecteurs-modèles en aveugle au lieu de lecteurs humains, paires originales écrites par la lane des cas cachés, addendum HumorDB daté, témoin « A seul » calculé par modèle du contraste, règle d’indépendance lexicale de l’annotation `F_i`. La révision 1 (`a2cdc753c0`) reste dans l’historique de la PR.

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

Aucun témoin ne peut être retiré après lecture des résultats. Les scores et cas de chaque témoin sont conservés dans le même rapport que l’analyse principale.

## 7. Prédiction, seuil et réfutation

**Prédiction primaire :** parmi les 36 paires cachées appariées par A, le classement `G` du modèle 35B-A3B sera d’accord avec la préférence majoritaire des lecteurs-modèles sur au moins **24 paires**, et sur au moins **8 paires de plus** que le modèle 0,8B. Les égalités du modèle ou des lecteurs et les cas indécis ne sont pas des accords. Le seuil de 24/36 est un seuil de décision fixé avant les données, testé contre le hasard par un test binomial unilatéral exact à `α = 0,05` (`P[X ≥ 24 | n=36, p=0,5] = 0,0326226676`) ; aucun seuil ne sera révisé après coup.

Le modèle 35B-A3B doit en outre dépasser chacun des quatre témoins sur le même critère d’accord avec les lecteurs-modèles, et battre son propre témoin A seul (§6.1). Si la règle primaire ou une comparaison aux témoins échoue, la prédiction n’est pas confirmée. Si les cas cachés admissibles sont moins de 36, si les droits ne sont pas établis, si l’accord entre lecteurs-modèles est insuffisant pour départager les cas, ou si une taille obligatoire manque, le résultat est **non concluant** selon la cause précise ; aucun changement de seuil ou remplacement d’items après ouverture n’est permis.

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
