# Pré-enregistrement — le passage des sondes (#35181) : un SAE appris sur le modèle de base lit-il encore son jumeau conversationnel ?

**Statut : scellé avant exécution.** Ce document est écrit et commité **avant**
le premier appel CUDA de la campagne ; il fixe le protocole, les seuils, les
témoins et ce qui réfute. Toute modification ultérieure de ce fichier est un
**amendement**, daté et motivé dans le fil de l'issue (#35181). Aucun chiffre
de la campagne n'est annoncé ici : les seuls nombres cités sont soit déjà
publiés dans le dépôt, soit des étalonnages de l'instrument faits sur un
modèle **hors campagne**, et chaque provenance est donnée.

- **Issue** : #35181, § « Les sondes : ce que nous avons, ce qui manque » et
  § « Deux préparatifs, sans attendre les résultats » (le passage des sondes,
  échéance 10/01, après le pilote ICT-25).
- **Règle appliquée** : celle de #35130 — fiche écrite et fusionnée avant
  toute mesure, quatre témoins, cas cachés choisis par une autre lane,
  résultats donnés par taille de modèle (#20299).
- **Lane** : `myia-ai-01:CoursIA-2`. **Échéance** : 10/01.
- **Amendements** : trois, datés des 30 et 31/12/2026 (voir « Amendements »
  ci-dessous). Le premier fixe des paramètres laissés ouverts sans changer
  les seuils ; le second gèle un suivi postérieur des cas cachés avant leur
  remise et ne modifie pas les critères scellés de la campagne canonique ; le
  troisième range les archives de fidélité du jumeau dans `traces/jumeau/` et
  ne touche à aucun seuil, critère ni chiffre.

---

## Amendements

### Amendement n° 1 — 30/12/2026

**Pourquoi cet amendement existe.** La fiche était scellée avant le premier
appel CUDA de la campagne. M1 et M2 ont été produites avant cet amendement ;
les deux témoins de M1 et le contrôle M3 ont été lancés ensuite. Les heures
précises ne sont pas conservées ici, faute d'une source UTC vérifiable.

**Ce que cet amendement ne fait pas.** Il ne modifie **aucun** seuil, il ne
déplace **aucun** critère, il ne publie **aucun** chiffre de mesure et il ne
change rien à la clause « ce qui réfute ». La lecture des résultats ne peut
donc pas s'ajuster après coup : ce qui était scellé reste scellé.

**Ce qui était déjà scellé, et reste inchangé** : le protocole ; le seuil
C1(a) (`fvu_jumeau ≤ fvu_base + 0,05`) ; le seuil C1(b) (`l0_measured = 50`) ;
le plancher d'ampleur de M1 (`fvu_jumeau` sous 0,7704 à la couche 7) ; la
clause « ce qui réfute » de M1 ; le seuil C2 (rho **strictement** supérieur au
maximum de la distribution nulle, 1000 permutations, **graine 0** — la graine
par défaut de l'organe `permutation_null_spearman`) et son plancher de
32/64 ; le seuil C3 (part divergente ≤ 2 %) ; les quatre témoins et leurs
valeurs attendues ; les issues affaiblissantes A1 à A4.

**Ce que cet amendement fixe** :

1. **La graine `G` du décodeur permuté : `G = 0`.** La fiche (§5, témoin 2)
   laissait `G` en paramètre libre ; or `--permute-decoder G` tire une
   permutation par graine, et un témoin dont la graine n'est pas fixée n'est
   pas rejouable par un tiers. La graine est fixée à `0` **avant** le
   lancement du témoin.
2. **Le répertoire de sortie des témoins : `traces/temoin/`.** La fiche
   annonçait `traces/temoin/…_temoin_constant_…npz` sans dire que l'organe
   compose lui-même le nom complet. Les noms réellement produits sont
   `traces/temoin/calib_fidelity_qwen3-1-7b_temoin_constant_layer14of28.npz`
   et `traces/temoin/calib_fidelity_qwen3-1-7b_temoin_permute0_layer14of28.npz`.
3. **Les commandes exactes, l'interpréteur et l'environnement.** Les trois
   sondes sont lancées par l'agent natif
   [extract_sae_fidelity.py](../../MyIA.AI.Notebooks/IIT/ICT-Series/scripts/extract_sae_fidelity.py)
   et [extract_sae_traces.py](../../MyIA.AI.Notebooks/IIT/ICT-Series/scripts/extract_sae_traces.py),
   avec l'interpréteur `C:\Users\MYIA\miniconda3\envs\coursia-sae\python.exe`
   (conda `coursia-sae`), depuis le répertoire
   `MyIA.AI.Notebooks/IIT/ICT-Series`, sous le lanceur gardé
   `scripts/ci/run_guarded.py` (deux gardes d'admission, verrou N=1 sur le
   device, réservation `held` écrite **avant** le premier appel CUDA et
   `released` au teardown, publication sur `ops/gpu-ledger`). Les commandes
   sont :

   ```text
   # M1 — fidélité du jumeau
   python scripts/extract_sae_fidelity.py \
     --model Qwen/Qwen3-1.7B \
     --sae-repo Qwen/SAE-Res-Qwen3-1.7B-Base-W32K-L0_50 \
     --layer-frac 0.5 --allow-sibling --out-dir traces/jumeau

   # M2 — traces sparse du jumeau
   python scripts/extract_sae_traces.py \
     --model Qwen/Qwen3-1.7B \
     --sae-repo Qwen/SAE-Res-Qwen3-1.7B-Base-W32K-L0_50 \
     --stage full --variant trained --allow-sibling --layer-frac 0.5

   # M3 — contrôle de relecture
   python scripts/reread_control.py \
     --model Qwen/Qwen3-1.7B --max-new-tokens 96 --max-gpu-gib 5 --self-test \
     --out runs/reread_control_qwen3-1-7b.json

   # témoins de M1 (§5) — deux lancements distincts, graine G = 0
   python scripts/extract_sae_fidelity.py ... --recon constant --out-dir traces/temoin
   python scripts/extract_sae_fidelity.py ... --permute-decoder 0 --out-dir traces/temoin
   ```

   L'artefact M1 est nommé `traces/jumeau/calib_fidelity_qwen3-1-7b_layer14of28.npz`
   ; celui de M2 `traces/ict21_sae_qwen3-17b_layer14of28_trained.npz`. Les
   traces du **modèle de base** ne sont pas re-produites : elles sont déjà
   dans le dépôt (`traces/ict21_sae_qwen3-17b-base_layer14of28_trained.npz`,
   produit par le même organe sur les mêmes jeux), et la fiche les renvoyait
   déjà comme référence publiée (§2.2).
4. **L'ordre réel d'exécution.** M1 puis M2, puis (après le présent
   amendement) les deux témoins de M1, puis M3. La fiche annonçait un ordre ;
   l'ordre effective est celui-ci, et il ne change rien aux seuils.

**A5 — les cas cachés n'ont pas été publiés (issue de procédure).** La §6
exige que l'empreinte sha256 du fichier de cas cachés soit publiée **avant la
première mesure**, et que les cas cachés soient choisis par une autre lane.
Cette désignation est une **dépendance externe non levée** : aucun fichier
de cas cachés n'a été fourni, donc aucune empreinte n'a été publiée et la
campagne a porté sur la seule batterie canonique `PROMPT_SETS` — publique et
stable depuis ICT-21. Conséquence écrite d'avance : ce qui suit est un
**étalonnage sur batterie connue**, et l'accord ou le désaccord sur un jeu
**caché** reste **non mesuré**. La conclusion de la campagne ne pourra pas
dire « la lentille se transfère, y compris sur des cas que la lane n'a pas
choisis » ; elle le dira sur la batterie canonique, et le cas caché restera
une extension à faire quand la désignation sera faite.

### Amendement n° 2 — critère de validation cachée, 31/12/2026

**Portée temporelle.** La campagne canonique et ses critères scellés sont déjà
terminés ; A5 reste déclenché pour cette campagne. Le présent amendement fixe,
avant la remise du contenu caché, un **test de suivi postérieur** sur une
batterie dont seule l'empreinte et les longueurs ont été publiées. Il ne rend
pas rétroactivement les cas cachés antérieurs à la première mesure.

**Fichier gelé.** La lane désignée a publié l'empreinte
`56bb9aac2b76ee99cfd72d8ea290f4fe12d434492e43549b7b3b165813adb625`, 40
textes (8 par jeu), 6 321 jetons, clés `code_python`, `math`, `prose_fr`,
`dialogue`, `narrative_en`. `narrative_en` est retenu : c'est la clé canonique
de `PROMPT_SETS`; aucun renommage ne sera fait. Le contenu n'a pas été remis ni
lu au moment de ce gel.

**Question unique.** Sur ces textes indépendants de la batterie de
construction, le profil M2 appris sur la base est-il conservé par le jumeau,
une fois exclue la position de tête qui dominait l'analyse canonique ? Ce test
porte sur M2 seulement ; il ne prétend pas mesurer M1/FVU ni M3.

**Protocole fixe.**

1. Utiliser les **mêmes 40 textes** pour la base et le jumeau, sur les mêmes
   modèles, SAE, couche 14/28, précision et organes que la mesure canonique.
   Vérifier à la source l'empreinte SHA-256 avant la première exécution.
2. Pour chaque séquence, exclure exactement **la position 0** (le premier
   jeton) avant d'agréger les activations. Agréger les positions restantes
   par jeton, comme `mean_activation_by_set`; ne pas équilibrer ou repondérer
   les prompts, ne pas choisir une autre longueur de tête après lecture.
3. Garder **sans changement** les 64 indices du panneau scellé sélectionné
   sur les prompts canoniques de base. Ne pas resélectionner de features sur
   les 40 textes cachés.
4. Comparaison principale : contraste signé `code_python − prose_fr` sur la
   base cachée contre le même contraste sur le jumeau caché. Statistique :
   rho de Spearman sur les 64 features ; nulle : 1 000 permutations des
   valeurs du jumeau sur ces 64 features, graine 0.
5. **Seuil principal, conjonctif** : rho observé strictement supérieur au
   maximum des 1 000 permutations (équivalent `p ≤ 1/1001`) **et** au moins
   32 des 64 features ont le même signe non nul dans les deux contrastes.
   Toute autre issue est rapportée « critère principal non franchi » ; aucun
   seuil ne sera ajusté.
6. Les deux comparaisons déjà désignées (`dialogue − narrative_en` et
   `code_python − math`) sont **secondaires descriptives** : publier rho,
   maximum nul et accord de signe avec les mêmes calculs, sans les substituer
   au critère principal ni sélectionner un résultat favorable.
7. Mesurer une fois, publier toutes les valeurs (positives ou négatives),
   l'empreinte, les commandes et les artefacts. Pas de relance sélective,
   d'exclusion supplémentaire, de correction de prompt ou de seuil après
   révélation du contenu.

**Limite de lecture.** Le témoin nul permute les features, comme C2 ; ce test
ne constitue pas un intervalle de confiance sur une population de prompts.
La batterie cachée fournit une validation indépendante de contenu, pas une
preuve de généralisation à tous les textes.

### Amendement n° 3 — le répertoire des archives du jumeau, 31/12/2026

**Pourquoi cet amendement existe.** Les archives de fidélité du jumeau
(`calib_fidelity_qwen3-1-7b_layer14of28.npz` et sa variante `sanspos0`) ont
été produites dans `traces/`, à l'emplacement que la fiche annonçait. Or le
registre des traces de calibration (`ict/sae_scales.py`) balaie
`traces/calib_fidelity_*.npz` et n'admet que les traces dont le modèle est
l'un des sept backbones enregistrés : une trace mesurée en appariement
`sibling` — le SAE appris sur la base, appliqué au jumeau — n'est pas une
calibration de backbone, elle n'a pas sa place dans ce registre. Les deux
archives du jumeau sont donc déplacées dans `traces/jumeau/`, comme les
témoins le sont dans `traces/temoin/`.

**Ce que cet amendement ne fait pas.** Il ne modifie aucun seuil, aucun
critère, aucun chiffre mesuré et aucune provenance : les deux fichiers sont
déplacés à l'octet près (empreinte SHA-256 inchangée pour les deux — seul le
chemin change). Il ne touche pas aux traces M2 (`ict21_sae_*`), qui ne
font pas partie de la famille balayée par le registre et restent en place.

**Ce qu'il fixe.**

1. **Les archives de fidélité du jumeau vivent dans `traces/jumeau/`.** Les
   commandes qui les produisent portent `--out-dir traces/jumeau` ; le
   tableau de la §3 et les chemins cités dans la fiche de résultats suivent.
2. **Le registre des calibrations n'est pas modifié.** Aucune trace de
   calibration d'un backbone enregistré n'est déplacée : le cliquet
   (`test_traces_committees_forment_un_cliquet_d_au_moins_quatre_backbones`)
   reste vérifié sur le même ensemble de traces qu'avant.

---

## 0. Objet — ce que la campagne mesure, et ce qu'elle ne mesurera pas

La question de #35181 tient en une ligne : *nos agents tournent sur
`qwen2.5:7b` et Qwen 4 35B-A3B ; six des sept SAE Qwen-Scope ont été appris
sur des modèles de base ; rien ne prouve que la sonde y lit encore la même
chose.* Le présent banc répond à cette question **sur une seule taille**, en
trois mesures :

| | Mesure | Question |
|---|---|---|
| **M1** | Fidélité de reconstruction | Le SAE reconstruit-il aussi bien les états du jumeau conversationnel ? |
| **M2** | Réponse connue d'avance | Retrouve-t-il, sur le jumeau, une réponse dont on connaît déjà la réponse ? |
| **M3** | Contrôle de relecture | Le moteur qui relit le texte mot pour mot aurait-il bien choisi les mêmes mots ? |

**Ce que la campagne ne mesurera pas, et le dit maintenant :**

- **Elle ne conclut pas sur les agents de production.** Aucun SAE n'est publié
  pour `qwen2.5:7b` ni pour Qwen 4 35B-A3B ; le banc porte sur une paire
  dont les deux membres existent, pas sur l'agent qu'on veut sonder.
- **Elle ne conclut pas sur une taille.** Une seule taille (§1). Les
  conclusions sont données par taille de modèle (#20299), pas généralisées.
- **Elle ne mesure pas le transfert « base → conversationnel » en général.**
  Elle mesure le transfert **de cette lentille vers ce jumeau**. La
  généralisation à d'autres paires exigerait d'autres bancs.
- **Elle ne valide pas la méthode de production (vLLM → relecture HF).** M3
  mesure ici la paire *même moteur, mêmes poids* (§4.3) ; vLLM n'est pas
  installé dans l'environnement `coursia-sae` (constat du 28/12, §4.3), et
  les GPU 0/1 qui portent le vLLM de la flotte ne se réservent pas. La
  question « la sonde lit-elle l'agent servi par vLLM ? » reste donc
  **ouverte**, et le banc livre de quoi la poser correctement.
- **Elle ne prouve pas qu'une sonde sert à quelque chose.** Une lentille qui
  reconstruit bien peut rester inutile ; la question « la sonde décode-t-elle
  un état, et l'agent s'en sert-il ? » est celle de #35181 § « Au moins deux
  lentilles, et une intervention », et n'est pas traité ici.

---

## 1. La taille : pourquoi 1,7 milliard

Le critère de #35181 est « sur une seule taille ». Trois contraintes
concourantes, et la plus petite taille qui les satisfait toutes :

1. **Un modèle de base et sa version conversationnelle** doivent exister.
   Pour Qwen3-1.7B, la carte du modèle conversationnel porte les balises
   `conversational` et `base_model:finetune:Qwen/Qwen3-1.7B-Base` (mesuré
   le 28/12 sur l'API Hugging Face) : le couple est documenté.
2. **Un SAE Qwen-Scope doit exister pour le modèle de base.** Les 14 dépôts
   `SAE-Res-*` publiés couvrent 7 backbones (1,7 B · 2 B · 8 B · 9 B · 27 B
   · 30B-A3B · 35B-A3B). Le plus petit est `Qwen3-1.7B-Base`. En dessous,
   `Qwen3-0.6B` existe bien avec sa version de base, mais **aucun SAE n'est
   publié** pour lui : la contrainte 2 est celle qui fixe la taille.
3. **L'instrument natif doit déjà savoir mesurer cette paire.**
   [organe de fidélité](../../MyIA.AI.Notebooks/IIT/ICT-Series/scripts/extract_sae_fidelity.py) a pour défaut `Qwen/Qwen3-1.7B-Base` et
   `Qwen/SAE-Res-Qwen3-1.7B-Base-W32K-L0_50` : les défauts de l'organe
   pointent déjà sur le couple.

**Ce qui est mesuré** (deux `config.json` lus le 28/12) : les deux jumeaux
ont **la même architecture** — `hidden_size` 2048, 28 couches,
`vocab_size` 151936, `tie_word_embeddings` à vrai, `dtype` bf16. Ils
diffèrent sur deux points, qui sont notés parce qu'ils interdisent de les
confondre : `max_position_embeddings` (32768 pour la base, 40960 pour le
conversationnel) et `eos_token_id` (151643 contre 151645).

---

## 2. Le modèle, et le piège que la campagne ferme

| Paramètre | Valeur scellée | Provenance |
|---|---|---|
| Modèle de base | `Qwen/Qwen3-1.7B-Base` | SAE Qwen-Scope ; `base_model` du `config.json` du SAE |
| Modèle jumeau | `Qwen/Qwen3-1.7B` | balise HF `base_model:finetune:Qwen/Qwen3-1.7B-Base` |
| SAE | `Qwen/SAE-Res-Qwen3-1.7B-Base-W32K-L0_50` | `d_model` 2048, `d_sae` 32768, `k` 50, `num_layers` 28, `hook_point` `resid_post` |
| Couche de lecture | **14 / 28** (`resid_post`) | la trace de référence du dépôt est à cette couche |
| Précision | bf16 | les SAE sont appris en pleine précision (`assert_bf16_readout`) |
| Textes | `PROMPT_SETS` (5 jeux) de [organe des traces](../../MyIA.AI.Notebooks/IIT/ICT-Series/scripts/extract_sae_traces.py) | batterie canonique, **identique** pour les deux modèles |
| Graines | aucune (mesures déterministes, pas d'échantillonnage) | le FVU, le contraste de features et la relecture ne sont pas des tirages |

### 2.1 Le piège : `d_model` ne distingue pas les familles

`check_sae_model_match` ne compare que `d_model`. Or **2048 est partagé** par
`Qwen3-1.7B-Base` (28 couches) et `Qwen3.5-2B-Base` (24 couches) : un SAE
appris sur le 1,7 B passe la garde existante sur le modèle de 2 B et lit les
features **à la mauvaise profondeur**, sans lever la moindre erreur. C'est un
défaut de l'instrument, pas une querelle de nomenclature.

La campagne l'expose parce qu'elle en a besoin : elle applique
volontairement un SAE à un modèle qui n'est pas celui du SAE. La garde
nouvelle `check_sae_pairing` (`ict/sae_traces.py`) distingue alors :

- **mode `exact`** — le modèle visé est celui du SAE : leswiches du
  `config.json` et de la fiche du modèle doivent concorder ;
- **mode `sibling`** (drapeau explicite `--allow-sibling`) — le modèle visé
  est le **jumeau** du modèle de base. Ce mode exige **deux** preuves : la
  **lignée déclarée** (balise HF `base_model:` de la carte du modèle visé)
  et l'**égalité d'architecture** avec le modèle de base (`d_model`,
  nombre de couches, vocabulaire). Sans les deux, le transfert est refusé.

Aucun des deux modes n'est un aveu de bonne volonté (« on l'a dit comme ça ») :
ils sont dans le
code, testés, et le mode `sibling` refuse un jumeau d'une autre lignée ou
d'une autre architecture.

### 2.2 Ce qui est déjà mesuré sur la base (référence, pas résultat)

Le dépôt contient la mesure du modèle de base à la couche 14/28
(`traces/calib_fidelity_qwen3-1-7b-base_layer14of28.npz`) :

- `fvu` corpus **0,6855** ; `reconstruction_mse` **522,005148** ;
- `l0_measured` **50,0** (le `k` de la release) ;
- **31889** features mortes sur 32768, soit **97,32 %** ;
- 2759 jetons au total ; par jeu : code_python 0,6849 · prose_fr 0,6862 ·
  dialogue 0,6898 · math 0,6798 · narrative_en 0,6918 ;
- à la couche 7 du même modèle : `fvu` **0,7704**.

Ces valeurs sont la **référence** contre laquelle le jumeau est lu. Elles ne
sont pas un résultat de la campagne.

### 2.3 Le biais, écrit avant le résultat

- **Le jumeau n'est pas « un modèle conversationnel » générique** : c'est le
  post-entraînement de Qwen lui-même (mode « thinking » et mode « non
  thinking » dans un seul modèle). Ce qui se transfère ici peut ne pas se
  transférer à une autre paire base → conversationnel.
- **La taille n'est pas celle des agents** (1,7 B contre 7 B et 35B-A3B).
  Le banc valide une **méthode**, sur une échelle ; il ne valide pas la
  sonde sur l'agent de production.
- **Le SAE n'a pas été appris sur le jumeau.** Le FVU du jumeau ne peut donc
  pas être meilleur que celui de la base : c'est la direction attendue, et
  elle est écrite ici pour que le signe ne s'invente pas après coup.
- **Le FVU est un ratio de variance, pas une distance.** Il ne dit pas *ce
  qui* change dans les états, seulement *combien* de variance n'est pas
  expliquée. M2 est la mesure qui porte le *contenu*.

---

## 3. Ce qui est enregistré, et comment

| Mesure | Artefact | Ce qu'il porte |
|---|---|---|
| M1 | `traces/jumeau/calib_fidelity_qwen3-1-7b_layer14of28.npz` | `counts_*`, `l0_vals_*`, rapport JSON, meta (modèle, SAE, couche, **appariement**) |
| M1 témoins | `traces/temoin/…_temoin_constant_…npz`, `…_temoin_permute<G>_…npz` | les mêmes quantités, reconstruction constante ou décodeur permuté |
| M2 | `traces/` (traces sparse des deux modèles) + `runs/sondes_m2_panneau.json` | panneau de features, contrastes signés, null de permutation |
| M3 | `runs/reread_control_<slug>.json` | part divergente par prompt, témoins, verdict |

Chaque artefact porte, sans exception : le modèle, le dépôt SAE, la couche,
le **mode d'appariement** (`exact` ou `sibling`), la graine, la précision, et
l'horodatage. Une trace qui ne dit pas avec quel modèle le SAE a été appris
ne permet pas de relire le résultat : c'est pourquoi `pairing` est dans la
meta de M1.

---

## 4. Les trois mesures

### 4.1 M1 — fidélité de la reconstruction

- **Instrument** : [organe de fidélité](../../MyIA.AI.Notebooks/IIT/ICT-Series/scripts/extract_sae_fidelity.py) (organe natif, aucun
  calcul dupliqué) et `ict/sae_calibration.py` pour les métriques (FVU, MSE,
  L0, features mortes), numpy-only.
- **Ce qui est confondu** : le texte. Les deux modèles reçoivent **les mêmes
  textes** ; rien de ce qui est observable ne distingue « le SAE reconstruit
  bien les états du jumeau » de « le SAE n'y lit rien ». C'est pourquoi la
  mesure est sur les états, pas sur la sortie.
- **Ce que l'instrument voit** : la part de variance du residual stream que
  la reconstruction SAE n'explique pas (`fraction_variance_unexplained`),
  par jeu de prompts et sur le corpus.
- **Sens attendu** : le FVU du jumeau n'est **pas meilleur** que celui de la
  base (le SAE n'a pas été appris sur lui).
- **Seuil (C1)**, écrit avant la mesure :
  - **(a)** `fvu_jumeau ≤ fvu_base + 0,05` sur le corpus ;
  - **(b)** `l0_measured = 50`, c'est-à-dire le `k` de la release : la
    statistique d'activation du code se transfère telle quelle. Ce critère
    n'est pas arbitrable — il est **déjà** appliqué par l'organe, qui lève
    si le L0 mesuré contredit la release.
- **Ampleur minimale** : si (a) est franchi mais que le FVU du jumeau
  dépasse le FVU de la base à la **couche 7** (0,7704, mesuré et publié
  dans le dépôt), alors la lentille n'est plus, sur le jumeau, plus
  informative qu'une lecture à une autre profondeur sur le modèle de base.
- **Ce qui réfute** : (a) franchi, (b) franchi, et le FVU du jumeau sous
  0,7704 → le transfert de fidélité est établi pour cette lentille. Si (a)
  est franchi mais que (b) est rompu, le résultat est « le jumeau active le
  code différemment » (et non « la lentille est fausse »).

### 4.2 M2 — la réponse connue d'avance

- **Instrument** : [organe des traces](../../MyIA.AI.Notebooks/IIT/ICT-Series/scripts/extract_sae_traces.py) (traces sparse), puis
  `ict/sae_traces.mean_activation_by_set` / `differential_features`, et
  `ict/reread_metrics.signed_contrast` / `permutation_null_spearman`.
- **La réponse connue d'avance** : le **panneau de 64 features** sélectionnées
  sur le **modèle de base** par la règle déjà dans le dépôt — `differential_features`,
  c'est-à-dire la variance **inter-jeux** de l'activation moyenne, qui
  désigne les features qui *distinguent les régimes* et non les plus actives
  en absolu. Sur ce panneau, le **contraste signé** entre deux jeux nommés
  (`code_python` moins `prose_fr`) est la réponse : elle est connue, parce
  qu'elle est calculée sur le modèle que le SAE a appris.
- **Ce qui est confondu** : les mots. Les deux jeux se distinguent déjà
  lexicalement (du code contre de la prose) ; un classement qui reproduirait
  cette différence lexicale ne dirait rien des états.
- **Ce que l'instrument voit** : sur le **même** panneau, le contraste signé
  du jumeau, et le rang de Spearman entre le profil de la base et celui du
  jumeau.
- **Seuil (C2)** : le rho observé doit être **strictement supérieur au
  maximum de la distribution nulle** obtenue en redistribuant au hasard les
  valeurs du jumeau sur les mêmes features (1000 permutations, graine
  scellée). Le seuil est donc **auto-calibré** : il ne dépend pas du
  résultat qu'il arbitre, et il vaut `p ≤ 1/1001`.
- **Ampleur minimale** : au moins **32 des 64** features du panneau doivent
  **garder le signe** de leur contraste sur le jumeau (celles qui
  s'activaient davantage sur le code s'activent encore davantage sur le code).
- **Ce qui réfute** : rho observé sous la nulle, ou accord de signe sous
  32/64 → la lentille **ne transfère pas les mêmes distinctions**. Conséquence
  écrite d'avance (§7, A2).

### 4.3 M3 — le contrôle de relecture

- **Instrument** : [organe de relecture](../../MyIA.AI.Notebooks/IIT/ICT-Series/scripts/reread_control.py) (nouveau ; `ict/reread_metrics.py`
  pour les métriques). Le serveur produit un texte en greedy ; le moteur qui
  expose les états le relit en teacher forcing, position par position ; on
  compte la part des positions où le moteur **choisit un autre mot** que
  celui que le serveur a émis.
- **Ce qui est confondu** : le texte produit. Un texte se relit mot pour mot
  et paraît identique ; rien n'y dit si le moteur l'aurait **choisi** comme
  cela. C'est tout l'objet du contrôle.
- **Ce que l'instrument voit** : la part divergente, position par position.
- **Ce qui est déjà étalonné** (mesuré le 28/12, **hors campagne**, sur
  `Qwen/Qwen3-0.6B`, qui n'est pas un modèle de la campagne) : la paire
  appariée (mêmes poids, génération avec cache contre passe complète) donne
  **1,25 %** de positions divergentes (2 sur 160), et le témoin « texte
  étranger » donne **100 %**. Le verdict de l'instrument est donc
  `TEMOINS_CONSISTENTS` sur ce modèle. C'est cet étalonnage qui justifie le
  plafond de 2 % ci-dessous, et non une intuition.
- **Seuil (C3)** : la part divergente de la paire appariée sur la paire
  1,7 B doit rester **≤ 2 %**. Si elle dépasse, le contrôle **n'est pas
  passé**, et la conséquence est écrite d'avance (§7, A3).
- **Ce qui est mesuré à côté, pour le même coût** : le témoin « deux tirages
  du même cas » (la génération est-elle reproductible ?) et le témoin « texte
  étranger ».
- **Piège mesuré le 28/12, à ne pas re-commettre** : comparer **toute** la
  suite, prompt compris, donne **36,9 %** de divergence sur un modèle et un
  moteur identiques. Les jetons du prompt ont été écrits par un humain : le
  choix du moteur n'a aucune raison de les reproduire. Seules les positions
  **générées** sont comparables, et l'instrument ne compare que celles.

---

## 5. Les quatre témoins

Les quatre témoins de #35130 sont définis pour un terrain de dissociation
(« A confond deux situations, B les sépare »). Le passage des sondes est un
**banc d'étalonnage**, pas une dissociation : il n'y a pas deux situations à
séparer, mais un instrument à valider sur une réponse connue, et qui doit
**échouer là où il doit échouer** (#35181, « la règle »). Les quatre témoins
sont donc instanciés dans la forme que chaque mesure permet, et l'on dit
explicitement quand un témoin n'a pas d'instance naturelle.

| Témoin | Forme dans M1 | Forme dans M2 | Forme dans M3 |
|---|---|---|---|
| **1. A seul** (le modèle, sans la sonde) | reconstruction **constante** (`--recon constant`) : le seul `b_dec`, sans aucune activation → FVU attendu ≈ 1 | le **contraste lexical** des deux jeux (sac de mots) : ce que les mots seuls disent du classement | la suite du serveur : elle ne diverge pas d'elle-même |
| **2. B aux étiquettes redistribuées** (même richesse, aucun sens) | **décodeur permuté** (`--permute-decoder G`) : chaque feature est lue dans la direction d'une autre → FVU attendu ≈ 1 | **null de permutation** : les valeurs du jumeau redistribuées sur les mêmes features → la distribution qui donne le seuil | **texte étranger** : une suite aléatoire de même longueur → divergence attendue 100 % |
| **3. Les mots seuls** | *pas d'instance naturelle* : la reconstruction SAE n'utilise pas les mots. Le témoin qui en tient lieu est le témoin 1 (une reconstruction qui n'utilise **aucune** activation). C'est dit plutôt que d'inventer | le contraste lexical doit **publier** ce que les mots seuls portent, et borne l'apport de la lentille | la relecture ne lit que les mots : sans les états, il n'y a rien à mesurer — c'est la raison d'être du banc |
| **4. Deux tirages du même cas** (connaître le bruit) | la mesure est **déterministe** (pas d'échantillonnage) : le bruit est nul par construction, et la référence est la trace déjà publiée, rejouée dans la même session | idem | **reproductibilité de la génération** : deux générations du même prompt donnent-elles le même texte ? C'est le bruit de fond du serveur |

Le témoin 2 est celui qui fait le travail : sans lui, un FVU de 0,69 ou un
rho de 0,8 ne veut rien dire, et la campagne ne pourrait pas distinguer une
mesure d'un artefact.

---

## 6. Les cas cachés

- Les **cas cachés** de ce banc sont des jeux de prompts **choisis par une
  autre lane** — une lane qui n'a écrit ni l'instrument ni cette fiche. Ils
  sont fournis comme un fichier JSON `{set_name: [textes]}` (canon
  `--prompts-json`, déjà présent dans l'organe des traces, et ajouté à
  l'organe de fidélité pour que **le même fichier** serve aux deux modèles :
  la condition « mêmes textes » l'exige).
- **L'empreinte sha256 du fichier est publiée après le gel de cette fiche et
  avant la première mesure.** Tant qu'elle n'est pas publiée, la campagne
  n'a pas commencé.
- La **batterie canonique `PROMPT_SETS`** reste la base connue de la
  réponse : elle n'est pas cachée, elle est publique et stable depuis
  ICT-21. Les cas cachés s'y ajoutent.
- **Dépendance externe, à lever par le coordinateur** : la désignation de la
  lane qui choisit les cas cachés. Tant qu'elle n'est pas faite, la mesure
  est en attente ; la lane continue son travail ailleurs (règle R9).

---

## 7. Les issues affaiblissantes, écrites avant la mesure

Une lecture qui ne peut que confirmer ne scelle rien. Les règles ci-dessous
sont écrites avant le premier appel CUDA, avec leur seuil, leur calcul et
leur conséquence.

- **A1 — le jumeau n'est pas un agent** (issue de portée). Un FVU correct sur
  `Qwen3-1.7B` ne dit rien de `qwen2.5:7b` ni de Qwen 4 35B-A3B : ni la
  taille, ni la famille, ni le mode de service ne sont les mêmes. Aucune
  formulation de sortie de la campagne ne doit porter « la sonde marche sur
  nos agents » ; la formule de sortie est « la sonde se transfère-t-elle de
  la base à son jumeau, à cette taille ».
- **A2 — la fidélité tient, la lecture ne transfère pas** (issue de
  résultat). Si M1 est franchi mais que C2 ne l'est pas (rho sous la nulle,
  ou accord de signe sous 32/64), alors le SAE reconstruit les états du
  jumeau **sans y porter les mêmes distinctions**. Conséquence écrite
  d'avance : la campagne conclut « fidélité conservée, distinctions non
  transférées », et la décision de #35181 — « on règle une lentille sur le
  modèle de l'agent, ou l'on garde le modèle de base » — **n'est pas**reportée
  sur le jumeau : elle reste ouverte, et l'on écrit que la seconde branche
  (régler une lentille sur le modèle de l'agent) devient la seule voie.
- **A3 — le contrôle de relecture n'est pas passé** (issue de résultat). Si
  la paire appariée du jumeau dépasse 2 % de positions divergentes, alors le
  moteur de relecture **ne rejoue pas le même agent**, même à poids
  identiques : le contrôle exigé par #35181 n'est pas satisfait. Conséquence
  écrite d'avance : la campagne publie ce chiffre comme un résultat **sur la
  méthode** — « relire par un autre moteur, à cette précision, n'est pas
  relire le même agent » — et **ne conclut rien** sur la validité d'une
  sonde appliquée à un agent servi par un autre moteur. La lecture par
  feature doit alors être justifiée autrement : par la robustesse de la feature,
  pas par l'identité du choix de mot.
- **A4 — les mots seuls suffisent** (issue de résultat). Si le contraste
  lexical des deux jeux **reproduit** le classement du panneau de features
  (rho élevé entre le profil lexical et le profil d'activation), alors la
  lentille n'apporte rien de neuf sur ce banc : ce que le panneau mesure est
  dans le texte. Conséquence écrite d'avance : la campagne conclut que le
  banc **ne discrimine pas** et n'est pas réutilisable tel quel pour des
  agents ; elle le dit, elle ne le présente pas comme un succès.
- **A5 — les cas cachés n'ont pas été publiés** (issue de procédure ; voir
  l'amendement n° 1). La §6 exige l'empreinte sha256 du fichier de cas cachés
  **avant la première mesure**, et le choix des cas par une autre lane. Cette
  désignation n'a pas été faite : aucun fichier de cas cachés n'a été fourni,
  et la campagne a porté sur la seule batterie canonique `PROMPT_SETS`.
  Conséquence écrite d'avance : ce qui suit est un **étalonnage sur batterie
  connue** ; l'accord ou le désaccord sur un jeu **caché** reste **non
  mesuré**, et la conclusion ne pourra pas le revendiquer.

---

## 8. Ressources, ordre et garde

- **Device** : GPU 2 de `myia-ai-01` (`CUDA_DEVICE_ORDER=PCI_BUS_ID`,
  `CUDA_VISIBLE_DEVICES=2` **sur la commande elle-même**). GPU 0/1 : vLLM
  permanent de la flotte, non réservables.
- **Deux gardes d'admission, mesurées juste avant le lancement** : charge de
  commit de l'hôte < 90 % (instrument : `scripts/ci/gpu_register.py --json`)
  et GPU 2 libre. Mesure du 28/12 : charge **66,9 %** (plafond 90 %),
  marge 126,9 Gio ; GPU 2 à 46 Mio utilisés, 0 % d'utilisation, 0 processus ;
  D: 323,8 Gio libres. La raison datée est publiée sur #1454.
- **Ordre** : la campagne ICT-25 occupait le GPU 2 le 29/12 ; la présente
  campagne passe après. Le 1,7 B tient en quelques
  Gio : la marge est large, la contention n'est pas le facteur limitant.
- **Un seul run à la fois** sur le device ; la trace écrite après le run,
  jamais avant.
- **Reprise** : l'organe de fidélité écrit son artefact en fin de run ; un run
  interrompu se relance sans perdre de mesure.
- **Le jumeau est une copie de poids, pas une archive** : il n'est **pas**
  dans le dépôt (3,4 Go de poids), et n'a rien à y faire. Seul l'artefact de
  mesure y entre, avec son appariement écrit.

---

## 9. Ce qui sera livré

1. Un **carnet neuf** (`MyIA.AI.Notebooks/IIT/ICT-Series/ICT-47-…-Python.ipynb`),
   comme l'exige #35181 (« chaque prolongement est un nouveau carnet ; le
   carnet jouet reste en place »), avec ses sorties committées ;
2. Les artefacts de M1, M2, M3 et de leurs témoins ;
3. Une **fiche de résultats dédiée**, écrite après la
   mesure, avec le verdict par critère et la liste des issues affaiblissantes
   qui se sont déclenchées ;
4. Un **commentaire sur #35181** qui renvoie à la fiche de résultat, y compris
   si le résultat est négatif.

---

Aucun chiffre de la campagne n'est annoncé dans ce document : il est écrit
avant la mesure, pour que la lecture ne puisse pas s'ajuster après coup.
