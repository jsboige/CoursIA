# ICT-35i — surprise appariée et gain factuel selon la taille

**Statut :** protocole proposé avant toute mesure du terrain #35130 ; aucun résultat n’est rapporté ici. Les cas cachés ne sont pas encore choisis et aucun modèle n’est interrogé dans le cadre de cette fiche.
**Issue :** [#35130](https://github.com/jsboige/CoursIA/issues/35130), terrain 1 ; articulation avec [#20301](https://github.com/jsboige/CoursIA/issues/20301) et le protocole de tailles [#20299](https://github.com/jsboige/CoursIA/issues/20299).
**Échéance de la fiche :** 2027-01-04. Les paramètres et l’empreinte des cas seront gelés avant la mesure de B.

## 1. Question et portée

À surprise de chute comparable, le classement de deux variantes humoristiques par le gain factuel `G` change-t-il entre les tailles 0,8B et 35B-A3B, et le classement du grand modèle rejoint-il plus souvent celui de lecteurs humains ? Les tailles intermédiaires prévues sont 2B, 4B et 9B. Elles décrivent une échelle, mais le contraste confirmatoire est fixé d’avance entre 0,8B et 35B-A3B.

La question porte sur un jugement de textes anglais. Elle ne démontre ni une théorie générale de l’humour, ni une chronologie de développement humain, ni une propriété de toutes les familles de modèles. Elle prolonge le cadre conceptuel de l’humour : la surprise textuelle n’est pas à elle seule une résolution, et une note de drôlerie est une observation relationnelle, pas une propriété calculée par le modèle.

Cette fiche prolonge ICT-35h sans répéter son expérience : ICT-35h applique `G` à un seul observateur, Qwen3-0.6B, sur les 30 paires canoniques et sans observation humaine indépendante. Ici, les cas cachés sont nouveaux, les modèles sont comparés selon la taille et la validation externe vient de lecteurs aveugles. Le présent protocole réutilise la définition de `G` et l’organe `ict/humor_subjective_compression.py` ; il ne crée pas un second score de compression.

## 2. Ce que les corpus apportent — et n’apportent pas

- **ColBERT** fournit des textes courts avec une étiquette binaire humour / non-humour. Cette étiquette ne constitue pas une note humaine de drôlerie, d’intensité ou de compréhension de la chute. La page IEEE DataPort du dataset déclare **CC BY 4.0** (DOI `10.21227/fw8e-z983`, accès aux fichiers sur abonnement) ; le miroir Hugging Face `CreativeLang/ColBERT_Humor_Detection` déclare **CC BY 2.0**. La licence MIT du dépôt de code ColBERT est celle du code, pas une licence qui remplacerait celle des données. Les textes proviennent de sources amont distinctes ; leurs droits propres ne sont pas établis par la seule étiquette de licence du miroir. Ces déclarations divergentes et la provenance imposent une vérification des droits sur chaque source avant de sélectionner ou de diffuser des items.
- **HumorDB** contient bien des jugements humains : classification binaire, note de drôlerie et comparaisons par paire. La carte officielle du dépôt indique **CC BY 4.0**. Mais les objets annotés sont des images, pas des textes ; plusieurs images renvoient à des sources originales externes dont les droits doivent être vérifiés individuellement. Ces notes ne sont donc pas une observation de la drôlerie de textes et HumorDB ne remplace pas le terrain textuel.

**Conséquence pré-enregistrée :** aucune note humaine adéquate n’est fournie par ColBERT, et les annotations de HumorDB ne sont pas transposables au texte. L’observation indépendante sera une annotation humaine neuve, en aveugle, sur des textes dont les droits de lecture et d’annotation auront été vérifiés avant leur choix. ColBERT n’est qu’un réservoir candidat : si la vérification des droits des sources amont échoue, l’équipe qui choisit les cas devra utiliser des textes originaux dont les droits sont clairs. Ce changement de matière sera consigné et daté avant toute mesure ; il ne sera pas présenté comme un résultat sur ColBERT.

## 3. Instruments A et B

### A — apparier la surprise

Pour le modèle `m`, un setup `c` et une continuation `y`, la surprise moyenne de chute est `S_m(y | c) = -mean(log P_m(token_i | c, tokens précédents))`, en nat par token. Le calcul est teacher-forced ; le tokenizer et la normalisation sont fixes par modèle. A compare les deux continuations à l’intérieur du même modèle 0,8B, jamais entre tokenizers de tailles différentes.

Chaque cas caché est une paire de continuations alternatives partageant le même setup et la même annotation factuelle. Les paires sont retenues par l’équipe indépendante à partir du modèle 0,8B : les continuations doivent différer d’au plus **0,05 nat par token** en surprise de chute selon A. Cette tolérance est fixée ici, pas ajustée aux résultats. Il faut au moins **36 paires** admissibles ; si le pool n’en fournit pas, le critère n’est pas abaissé et la fiche de résultats conclut que le terrain n’a pas fourni le nombre pré-enregistré.

### B — classer le gain factuel de l’observateur

Pour chaque paire `i`, le setup `c_i`, la continuation `y` et l’annotation factuelle humaine fixe `F_i`, l’organe ICT-35h calcule :

`G_{m,i}(y) = L_m(F_i | c_i) − L_m(F_i | c_i + y)`.

`L` est le coût teacher-forced des tokens de l’annotation, en bits, avec le format de contexte fixé par l’organe. `G > 0` signifie que, pour cet observateur, la continuation rend cette même annotation factuelle plus courte à décrire que le setup seul. Pour les deux continuations d’une paire, le classement B est le signe de `ΔG_{m,i} = G_{m,i}(y_1) − G_{m,i}(y_2)` ; une valeur nulle est une égalité. L’annotation `F_i` est identique dans les deux bras, comme dans ICT-35h, afin que sa longueur ne fabrique pas leur différence.

Le modèle classe `y_1` devant `y_2` si `ΔG > 0`, et inversement si `ΔG < 0`. Il n’y a ni prompt de préférence libre ni explication générée. Le protocole est donc un test de l’accord entre un classement par gain factuel et le jugement humain de drôlerie, pas une prétention que `G` mesure directement le rire ou le plaisir.

L’organe actuel est figé sur `Qwen/Qwen3-0.6B` et le banc canonique de 30 paires. Avant tout score confirmatoire, son extension doit accepter les cas cachés et chaque identifiant de modèle/révision sans changer la formule de `G`; les tests doivent prouver que le comportement ICT-35h reste inchangé pour son usage scellé. L’extension et les tests seront gelés avant toute inférence sur les cas cachés. Une taille indisponible sera déclarée manquante, jamais remplacée silencieusement par une autre.

## 4. Observation indépendante

Au moins **six lecteurs humains indépendants**, répartis en deux panels séparés de trois, voient chaque paire dans un ordre aléatoire, sans nom de modèle, score, provenance de sélection ni taille. Ils choisissent la continuation la plus drôle ou « égalité / impossible à décider », puis indiquent séparément si le sens de chaque chute leur paraît compris. La majorité stricte des six forme l’observation de drôlerie ; sans majorité, la paire est indécise et compte comme échec pour la prédiction, sans exclusion après coup. Les réponses de compréhension restent un résultat secondaire descriptif.

Cette observation est indépendante de B : les humains ne voient pas les réponses des modèles et ne produisent pas les annotations factuelles `F_i`. Les annotations factuelles sont figées avant les scores et ne sont pas des étiquettes de drôlerie. Aucune note existante de ColBERT ne sera renommée « annotation humaine » ; les jugements de HumorDB ne seront pas réutilisés comme annotations textuelles.

## 5. Cas cachés et intégrité du protocole

Après gel et relecture de cette fiche, une lane qui n’a écrit ni A ni B choisit les textes et forme les paires cachées. Elle tient le registre des exclusions de provenance/licence et vérifie l’appariement A avec le modèle 0,8B, sans ouvrir de score B. Les 30 paires canoniques et annotations d’ICT-35h, les items de calibration ou d’essai, et tout item déjà utilisé pour régler un prompt, un seuil ou un instrument sont exclus du jeu caché. Les 36 paires confirmatoires doivent être disjointes de ces matériaux.

Avant la mesure confirmatoire, la lane publie le SHA-256 du manifeste des identifiants, setups, continuations normalisées, annotations factuelles et paires, ainsi que la règle de normalisation ; les textes eux-mêmes restent hors du dépôt si leur redistribution n’est pas explicitement autorisée. Si l’indépendance, les droits ou la disjonction ne peuvent pas être établis, le jeu ne compte pas comme confirmation et le rapport le dit.

## 6. Témoins obligatoires

1. **A seul :** classement par surprise A, sans jugement B ; il vérifie qu’un écart résiduel de surprise n’explique pas l’accord humain.
2. **B aux étiquettes redistribuées :** permutation des préférences humaines entre paires, préservant leur distribution mais détruisant leur correspondance avec les textes.
3. **Mots seuls :** baseline lexicale fixée avant mesure (recouvrement de contenu après normalisation), sans modèle de langue ni explication sémantique.
4. **Deux tirages du même cas :** les deux panels humains indépendants de trois lecteurs chacun jugent les mêmes paires ; leur accord estime le bruit de l’observation sans changer les textes.

Aucun témoin ne peut être retiré après lecture des résultats. Les scores et cas de chaque témoin sont conservés dans le même rapport que l’analyse principale.

## 7. Prédiction, seuil et réfutation

**Prédiction primaire :** parmi les 36 paires cachées appariées par A, le classement `G` du modèle 35B-A3B sera d’accord avec la préférence humaine majoritaire sur au moins **24 paires**, et sur au moins **8 paires de plus** que le modèle 0,8B. Les égalités du modèle ou des lecteurs et les cas indécis ne sont pas des accords. Le seuil de 24/36 est un seuil de décision fixé avant les données, testé contre le hasard par un test binomial unilatéral exact à `α = 0,05` (`P[X ≥ 24 | n=36, p=0,5] = 0,0326226676`) ; aucun seuil ne sera révisé après coup.

Le modèle 35B-A3B doit en outre dépasser chacun des quatre témoins sur le même critère d’accord humain. Si la règle primaire ou une comparaison aux témoins échoue, la prédiction n’est pas confirmée. Si les cas cachés admissibles sont moins de 36, si les droits ne sont pas établis, si la répétabilité humaine est insuffisante pour départager les cas, ou si une taille obligatoire manque, le résultat est **non concluant** selon la cause précise ; aucun changement de seuil ou remplacement d’items après ouverture n’est permis.

Les tailles 2B, 4B et 9B servent à décrire où les inversions du classement `G` apparaissent et si la tendance est monotone. Ces lectures sont secondaires : elles ne sauvent pas un échec du contraste primaire. La liste des tailles et les identifiants/révisions réellement utilisés seront gelés dans un addendum avant toute inférence ; toute taille absente sera nommée avec sa raison, conformément à #20299.

## 8. Ce qui réfuterait l’idée

L’idée que le gain factuel `G` rejoint mieux le jugement humain à grande taille, après contrôle de la surprise, n’est pas soutenue si le 35B-A3B ne franchit pas le seuil humain, ne surpasse pas le 0,8B de l’ampleur fixée, ou ne bat pas un témoin. Une inversion de classement seule n’est pas une confirmation : elle doit aller dans le sens de la préférence humaine indépendante. La fiche de résultats rapporte aussi les échecs, les égalités, les cas exclus pour droits et les tailles non disponibles.

## 9. Limites et sources

- Les textes ColBERT sont en anglais et mêlent des sources d’origine différente ; les conclusions ne s’étendent pas au français ni à l’ensemble des genres d’humour.
- La licence déclarée d’un corpus dérivé ne tranche pas automatiquement les droits des textes sources. Aucun texte ne sera ajouté au dépôt par cette fiche.
- HumorDB apporte une preuve d’existence d’annotations humaines de drôlerie, mais sur des images : cela ne valide pas les notes humaines recherchées ici.
- `G` mesure une baisse du coût d’une annotation factuelle pour un observateur de langue ; ce n’est ni un jugement humain, ni une mesure directe de drôlerie, de plaisir ou de rire.
- La comparaison de tailles confond potentiellement taille, entraînement, tokenizer et données de pré-entraînement. Les modèles seront de la gamme annoncée par #20299 ; les identifiants et révisions exactes seront gelés dans l’addendum. Une différence ne sera attribuée à la taille seule que si les modèles sont de la même famille et que le protocole le permet ; sinon, elle sera décrite comme un contraste entre modèles.
- L’annotation factuelle humaine peut porter un biais d’interprétation. L’observation humaine de drôlerie est distincte et aveugle aux scores, mais elle reste une mesure de lecteurs recrutés pour ce protocole, pas une propriété universelle.

Sources de droits et de structure consultées : [ColBERT sur IEEE DataPort](https://ieee-dataport.org/documents/colbert-dataset-200k-short-texts-humor-detection) · [miroir ColBERT sur Hugging Face](https://huggingface.co/datasets/CreativeLang/ColBERT_Humor_Detection) · [HumorDB sur Hugging Face](https://huggingface.co/datasets/kreimanlab/HumorDB) · [comparatif ICT des corpus](../../MyIA.AI.Notebooks/IIT/ICT-Series/ict/humor_corpora.py) · [organe de gain factuel ICT-35h](../../MyIA.AI.Notebooks/IIT/ICT-Series/ict/humor_subjective_compression.py) · [cadre conceptuel de l’humour](humour-cadre-conceptuel.md) · [pré-enregistrement ICT-35e](ict35e-compression-humour-pre-enregistrement.md) · [pré-enregistrement ICT-35h](ict35h-compression-humour-subjective-pre-enregistrement.md).
