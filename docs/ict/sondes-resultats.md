# Résultats du passage des sondes (#35181) — un SAE appris sur la base lit-il son jumeau conversationnel ?

**Fiche de résultats.** Elle est écrite **après** la mesure, comme le
demande le protocole : le protocole et les seuils sont dans
[`sondes-pre-enregistrement.md`](sondes-pre-enregistrement.md) (scellé avant
le premier appel CUDA, amendement n° 1 du 30/12/2026) ; cette fiche ne les
modifie pas, elle les applique. Le carnet qui lit les mêmes artefacts et
applique les mêmes seuils est
[`ICT-50-SondesJumeauConversationnel-Python.ipynb`](../../MyIA.AI.Notebooks/IIT/ICT-Series/lentilles/ICT-50-SondesJumeauConversationnel-Python.ipynb).

- **Issue** : #35181, § « Les sondes : ce que nous avons, ce qui manque ».
- **Lane** : `myia-ai-01:CoursIA-2`.
- **Date des mesures** : 30/12/2026 (la fiche ne conserve pas d'horodatages de run vérifiables à la source).
- **Suivi postérieur** : 31/12/2026 — sur une batterie de cas cachés choisie par
  une autre lane (amendement n° 2), voir §7 ; et sur une **nouvelle extraction**
  de la M1, sans la position initiale de chaque texte, voir §8 ; la mesure
  scellée ci-dessus n'est pas modifiée.
- **Modèles** : base `Qwen/Qwen3-1.7B-Base`, jumeau conversationnel
  `Qwen/Qwen3-1.7B` (mêmes dimensions, entraînement différent) ; SAE
  `Qwen/SAE-Res-Qwen3-1.7B-Base-W32K-L0_50`, couche 14/28, `k = 50`.
- **Batterie** : `PROMPT_SETS` canonique, 5 jeux de 4 prompts, **les mêmes
  textes pour les deux modèles** (vérifié jeton par jeton sur les 20
  séquences).

---

## 1. Verdict par critère

Les seuils sont ceux de la fiche scellée ; rien n'a été déplacé après la
mesure (amendement n° 1 : la graine du décodeur permuté, le répertoire des
témoins, les commandes, l'ordre réel — **aucun seuil**).

| Critère | Ce qu'il demandait | Ce qui est mesuré | Verdict |
|---|---|---|---|
| **C1(a)** | `fvu_jumeau ≤ fvu_base + 0,05` | 0,7104 ≤ 0,7355 (population scellée) | **franchi** (marge 0,0251) |
| **C1(b)** | `l0_measured = 50` | 50,0 (top-k de la release) | **franchi mécaniquement** ; ce n'est pas une preuve de transfert des statistiques d'activation |
| **C1 — ampleur** | `fvu_jumeau < 0,7704` (FVU de la base à la couche 7) | 0,7104 | **franchi** |
| **C1 — témoin 1** | reconstruction constante : FVU ≈ 1 | 1,0090 | **conforme** |
| **C1 — témoin 2** | décodeur permuté : FVU ≈ 1 | 2,0429 | **conforme** (pires que la constante) |
| **C2** | rho strictement au-dessus du maximum de la nulle (1 000 permutations, graine 0) | 0,8072 > 0,3755, p = 0,0010 | **franchi** |
| **C2 — plancher de signes** | au moins 32 / 64 gardent leur signe | 61 / 62 comparables | **franchi** |
| **C3** | part divergente ≤ 2 % | 0,83 % | **franchi** |
| **A4** | les mots seuls ne doivent pas reproduire le classement | le témoin bag-of-words donne rho 0,1286, mais le contrôle fort same-token donne rho 0,8868 sur 57,95 % des positions couvertes | **non tranché par le témoin faible ; requalification requise** |
| **A5** | cas cachés publiés avant la première mesure | **aucun cas caché : la désignation n'a pas été faite** | **déclenché** |

La clause « ce qui réfute » de la fiche, pour M1 (C1(a) franchi, C1(b)
franchi, FVU du jumeau sous 0,7704), s'applique : **le transfert de fidélité
est établi pour cette lentille, à cette taille**, sur la métrique agrégée
scellée. C1(b) constate que le L0 mesuré vaut le top-k fixé à 50 par la
release ; ce point mécanique ne démontre pas à lui seul un transfert des
statistiques d'activation.

Le tableau ci-dessus est la **mesure scellée** : il est inchangé. L'analyse
postérieure du §3 (le premier jeton porte le panneau ; le transfert sur des
textes disjoints) est **ajoutée après coup** et ne déplace aucun seuil. Le
suivi du §7 (batterie de cas cachés choisie par une autre lane) et la mesure
du §8 (M1 sans la position initiale) sont eux aussi **postérieurs** : ils
dépassent les lignes datées du §1 et du §5 sans les réécrire — en particulier
la ligne A5, franchie le 31/12, et la FVU sans premier jeton, mesurée.

---

## 2. M1 — la fidélité

| Mesure | FVU | L0 | MSE | Features mortes |
|---|---:|---:|---:|---:|
| Base | 0,6855 | 50,0 | 522,0 | 97,32 % (31 889 / 32 768) |
| Jumeau | 0,7104 | 50,0 | 554,0 | 97,48 % (31 943 / 32 768) |
| Témoin — reconstruction constante | 1,0090 | 50,0 | 786,9 | 97,48 % |
| Témoin — décodeur permuté (G = 0) | 2,0429 | 50,0 | 1 593,3 | 97,48 % |

Le FVU par jeu, sur le jumeau : `code_python` 0,7066 · `prose_fr` 0,7028 ·
`dialogue` 0,7069 · `math` 0,7175 · `narrative_en` 0,7224 (base : 0,6849 /
0,6862 / 0,6898 / 0,6798 / 0,6918).

**Lecture.** Le jumeau se reconstruit **un peu moins bien** que la base
(+0,0249 de FVU), comme le sent le protocole. Les deux témoins disent que cet
écart n'est pas un artefact : sans aucune activation, la reconstruction tombe
à un FVU de 1,009 (≈ 1, comme attendu) ; avec un décodeur permuté, elle
tombe à 2,043 — **pires que de ne rien reconstruire**. La reconstruction SAE
du jumeau (0,7104) est donc nettement meilleure que les deux témoins, et c'est
ce qui rend 0,71 un chiffre et non un artefact.

**Réserve de mesure, à ne pas perdre de vue.** 97,48 % des features du jumeau
(31 943 / 32 768) sont classées mortes par le critère du calibrateur : actives
sur moins de 1 % des 2 759 tokens. Cela ne signifie pas qu'elles ont toutes
une activation nulle : exactement 18 419 / 32 768 (56,21 %) ont un compteur
`counts_total == 0`. Cette forte sparsité borne ce qu'un SAE top-k à 50 peut
montrer sur un contexte long. Un SAE plus large (l0 > 50) n'est pas dans le
périmètre de cette campagne.

La FVU sans le premier jeton a été **mesurée après coup**, sur une nouvelle
extraction des deux modèles (§8, 31/12/2026) : **0,2930** pour la base et
**0,3811** pour le jumeau, contre 0,6855 et 0,7104 sur la population scellée.
Les archives commitées ne portaient ni activations cachées, ni reconstructions,
ni résidus par jeton : le recalcul demandait bien une nouvelle extraction.
La mesure scellée ci-dessus est inchangée ; le §8 est une analyse postérieure
et ne déplace aucun seuil.

---

## 3. M2 — le transfert des distinctions

Panneau de **64 features** sélectionnées sur la **base** par variance
inter-jeux de l'activation moyenne (`ict.sae_traces.differential_features`),
contraste signé `code_python` − `prose_fr`, rho de Spearman entre le profil
de la base et celui du jumeau, nulle de permutation auto-calibrée (1 000
permutations, graine 0).

| Paire | rho observé | rho nulle (max) | p | Signes | rho lexical |
|---|---:|---:|---:|---:|---:|
| **`code_python` vs `prose_fr`** (scellée) | **0,8072** | 0,3755 | 0,0010 | 61 / 62 | 0,1286 |
| `dialogue` vs `narrative_en` (supplémentaire) | 0,8171 | 0,4537 | 0,0010 | 57 / 59 | 0,3666 |
| `code_python` vs `math` (supplémentaire) | 0,8039 | 0,4628 | 0,0010 | 59 / 60 | 0,1822 |

Les deux paires supplémentaires sont calculées **en plus** de la paire
scellée, jamais à sa place ; elles ne modifient aucun seuil.

**Le témoin lexical (A4) est requalifié.** Le témoin initial bag-of-words
(rho 0,1286) est trop faible pour soutenir l'affirmation que le classement
mesuré « n'est pas dans le texte ». Un contrôle plus fort, leave-one-prompt-out,
compare chaque prompt jumeau aux activations du **même jeton** sur les autres
prompts de base, en excluant la position initiale. Sur les positions où le
contrôle fournit un témoin lexical, les rho vers le profil de base sont :

| Paire | rho vers base | rho même position | couverture |
|---|---:|---:|---:|
| `code_python` vs `prose_fr` | 0,8868 | 0,8984 | 660 / 1 139 (57,95 %) |
| `dialogue` vs `narrative_en` | 0,8465 | 0,8730 | 512 / 968 (52,89 %) |
| `code_python` vs `math` | 0,6668 | 0,6765 | 802 / 1 253 (64,01 %) |

Ce contrôle reproduit fortement les profils d'activation sur les positions
couvertes. Il ne prouve pas une causalité lexicale et ne couvre pas toutes les
positions, mais suffit à invalider la conclusion tirée du seul rho bag-of-words.
Le verdict A4 doit donc rester **ouvert / non tranché** par ce témoin faible ;
la campagne ne peut plus affirmer que le classement n'est pas dans le texte.

### L'analyse postérieure : le premier jeton porte le panneau

Cette analyse est **postérieure** : elle est écrite après la mesure, elle ne
modifie ni la mesure scellée ni aucun seuil, et elle est produite par le même
organe (`MyIA.AI.Notebooks/IIT/ICT-Series/scripts/analyse_sondes_panneau.py`, clé `posthoc` du rapport JSON).

Ce qu'elle mesure : quelle part de la masse du panneau vient du **premier jeton
seul** — la position 0 de chaque séquence.

| Ce qui est mesuré | Valeur |
|---|---|
| Part de la masse du panneau portée par le seul premier jeton (toutes features) | **91,7 %** |
| Part médiane par feature | **99,8 %** |
| Features dont plus de 90 % de la masse vient du premier jeton | **54 / 64** |

Autrement dit : le panneau publié est fortement dominé par le premier jeton
(54 / 64 features ont plus de 90 % de leur masse à cette position). Le panneau
recalculé sur les mêmes traces sans la première position ne partage avec lui
que **13 / 64** features.

Le transfert, lui, ne s'appuie pas sur ce premier mot. Sur le panneau
recalculé sans premier jeton et les positions sans première position :

| Paire | rho base/jumeau | rho nulle (max) | p | Signes |
|---|---:|---:|---:|---:|
| `code_python` vs `prose_fr` | **0,882** | 0,391 | 0,0010 | 53 / 55 |
| `dialogue` vs `narrative_en` | **0,922** | 0,318 | 0,0010 | 37 / 39 |
| `code_python` vs `math` | **0,970** | 0,381 | 0,0010 | 51 / 53 |

Les rho post-hoc sans position initiale sont supérieurs à celui de la paire
scellée complète. Cela montre que le transfert M2 n'est pas limité à la
position initiale ; cela ne résout pas A4, puisque le contrôle same-token
reproduit lui aussi fortement le profil de base sur les positions couvertes.

### Le transfert sur des textes disjoints

Chaque jeu compte 4 prompts ; on les coupe en deux moities (les 6 découpes
possibles) et on compare le contraste calculé sur une moitié à celui calculé sur
la moitié **complémentaire**. `base/base` est la cohérence interne du contraste
sur des textes qu'il n'a pas vus ; `base/jumeau` est le **transfert** mesuré
sur des textes disjoints. Les valeurs sont les moyennes des 6 découpes ; le
détail des découpes est dans le rapport JSON.

| Paire | Configuration | base/base | base/jumeau |
|---|---|---:|---:|
| `code_python` vs `prose_fr` | scellée | 0,747 | 0,637 |
| `dialogue` vs `narrative_en` | scellée | 0,769 | 0,772 |
| `code_python` vs `math` | scellée | **−0,114** | **−0,238** |
| `code_python` vs `prose_fr` | sans premier jeton | 0,768 | 0,706 |
| `dialogue` vs `narrative_en` | sans premier jeton | 0,860 | 0,827 |
| `code_python` vs `math` | sans premier jeton | 0,656 | 0,633 |

**Lecture.** Dans la configuration scellée, le transfert sur `code_python` vs
`math` **change de signe** sur des textes disjoints (−0,114 et −0,238) : le
classement de cette paire ne survit pas au changement de moitié. C'est
compatible avec une forte contribution de la position initiale, mais ne
l'établit pas à lui seul. Sans le premier jeton, les trois estimations
base/jumeau sur textes disjoints sont positives (0,706 / 0,827 / 0,633).

Ce que la campagne dit du transfert est donc **borné** : il est établi sur la
batterie canonique, il est plus net une fois le premier jeton retiré, et il ne
survit pas à une découpe des textes pour la paire `code_python` vs `math` tant
que le panneau porte le premier jeton.

---

## 4. M3 — le contrôle de relecture

La production est un appel `in_process_generate` sur des prompts bruts ; aucun
serveur vLLM ni gabarit de conversation (chat template) n'a été utilisé. M3
vérifie la relecture cohérente de ces générations contrôlées, pas la
reproduction complète d'une session d'agent servie en production.

Cinq prompts (un par jeu), 96 tokens générés par prompt, 480 positions
générées comparées.

| Cas | Positions | Divergentes | Part |
|---|---:|---:|---:|
| Paire appariée | 480 | 4 | **0,83 %** (plafond 2 %) |
| Témoin « texte étranger » | 96 | 96 | **100 %** |

Verdict de l'instrument : `TEMOINS_CONSISTANTS`. Le seuil C3 porte sur les
480 positions agrégées. Par jeu, `prose_fr` diverge sur 3/96 positions (3,12 %)
et `narrative_en` sur 1/96 (1,04 %) ; les trois autres jeux ont 0/96. Le
franchissement agrégé ne signifie donc pas que chaque jeu reste sous 2 %.

Le moteur relit de façon cohérente ces générations in-process, et l'instrument
distingue la relecture appariée du témoin étranger ; cela ne certifie pas un
agent servi en production.

---

## 5. Ce que la campagne dit, et ce qu'elle ne dit pas

**Datation de ce paragraphe.** Il décrit la campagne au **30/12/2026**, tel
qu'il était écrit ce jour-là ; il n'est pas réécrit. Le §7 (suivi postérieur
sur une batterie de cas cachés choisie par une autre lane) et le §8 (FVU sans
la position initiale, mesurée sur une nouvelle extraction) le **dépassent**
sans le corriger : ce qui est devenu faux depuis l'est écrit en clair dans
ces deux sections, ici reste daté.

**Elle dit.** À cette taille (1,7 B), un SAE appris sur `Qwen3-1.7B-Base`
**transfère** à son jumeau conversationnel sur les mesures agrégées scellées
(C1, C2). L'analyse M2 postérieure sans premier jeton donne des rho de 0,882 /
0,922 / 0,970 et un transfert positif sur les trois découpes de textes
complémentaires. En revanche, A4 n'est pas résolu : le témoin bag-of-words est
insuffisant et le contrôle same-token reproduit fortement les profils sur
~53–64 % des positions couvertes. Le contrôle M3 est cohérent pour la
production `in_process_generate` décrite ci-dessus, pas une preuve de rejeu
d'un agent servi en production.

**Elle ne dit pas.**

- **Rien sur nos agents** (A1) : ni `qwen2.5:7b`, ni Qwen 4 35B-A3B. La
  taille, la famille et le mode de service diffèrent. La formule de sortie
  reste « la lentille se transfère-t-elle de la base à son jumeau, **à cette
  taille** ».
- **Rien sur un jeu caché** (A5) : la désignation de la lane qui choisit les
  cas cachés n'a pas été faite, aucun fichier de cas cachés n'a été fourni,
  et la campagne porte sur la seule batterie canonique. Le mot « caché » n'a
  qu'un sens quand une autre lane choisit les cas ; ici, il n'y en a pas.
- **Rien sur la FVU sans premier jeton** : les traces conservées ne portent
  pas les activations cachées, reconstructions et résidus par jeton requis.
  Le recalcul demande une nouvelle extraction ; elle n'a pas été lancée, car
  la garde de mémoire hôte était ORANGE.
- **Rien sur un SAE à `l0 > 50`** : la forte proportion de features mortes
  (seuil d'activité <1 % des tokens, et non activation strictement nulle)
  borne la lecture de cette release ; ce n'est pas une mesure de transfert.
- **Rien sur la reproduction d'un agent servi** : prompts bruts et génération
  in-process, sans template conversationnel ni serveur vLLM.
- **Rien sur un panneau qui ne serait pas un panneau de premier jeton** : le
  panneau mesuré est un panneau de premier jeton (91,7 % de sa masse), et le
  transfert de la paire `code_python` vs `math` ne survit pas à une découpe
  des textes tant que ce panneau est conservé (§3). Ce qui est établi, c'est
  le transfert **sans** le premier jeton.

**Ce que cela ouvre.** La question de #35181 — « règle-t-on une lentille sur
le modèle de l'agent, ou garde-t-on le modèle de base ? » — reçoit une
réponse **positive et bornée** : à 1,7 B, le chemin « garder le SAE de la base
et l'appliquer au jumeau » est viable. Il reste à le mesurer aux tailles qui
servent réellement (7 B et au-delà), et à le refaire sur une batterie de cas
choisis par une autre lane.

---

## 6. Artefacts

| Artefact | Contenu |
|---|---|
| `traces/jumeau/calib_fidelity_qwen3-1-7b_layer14of28.npz` | M1, jumeau |
| `traces/calib_fidelity_qwen3-1-7b-base_layer14of28.npz` | M1, base (déjà dans le dépôt) |
| `traces/temoin/calib_fidelity_qwen3-1-7b_temoin_constant_layer14of28.npz` | M1, témoin 1 |
| `traces/temoin/calib_fidelity_qwen3-1-7b_temoin_permute0_layer14of28.npz` | M1, témoin 2 (G = 0) |
| `traces/ict21_sae_qwen3-17b_layer14of28_trained.npz` | M2, traces sparse du jumeau |
| `runs/sondes_m2_panneau.json` | M2, panneau, contrastes, nulle, témoin lexical |
| `runs/reread_control_qwen3-1-7b.json` | M3, contrôle de relecture et témoins |
| `MyIA.AI.Notebooks/IIT/ICT-Series/scripts/analyse_sondes_panneau.py` | l'organe du panneau (appelle les organes natifs de la série) |
| `runs/i2_cas_caches.json` | la batterie cachée du suivi postérieur (40 textes, 8 par jeu) |
| `traces/ict51_caches_qwen3-17b-base_layer14of28_trained.npz` | suivi postérieur, traces sparse de la base |
| `traces/ict51_caches_qwen3-17b_layer14of28_trained.npz` | suivi postérieur, traces sparse du jumeau |
| `runs/sondes_m2_panneau_caches.json` | suivi postérieur, contrastes, nulle, verdicts |
| `MyIA.AI.Notebooks/IIT/ICT-Series/scripts/analyse_sondes_panneau_caches.py` | l'organe du suivi postérieur (revérifie l'empreinte avant de lire) |
| `runs/sondes_m2_panneau_caches_posthoc.json` | §7.4, panneau sans premier jeton appliqué aux cas cachés |
| `MyIA.AI.Notebooks/IIT/ICT-Series/scripts/analyse_sondes_panneau_caches_posthoc.py` | l'organe du §7.4 (panneau du §3 appliqué aux cas cachés) |
| `traces/calib_fidelity_qwen3-1-7b-base_sanspos0_layer14of28.npz` | §8, M1 de la base, population sans la position initiale |
| `traces/jumeau/calib_fidelity_qwen3-1-7b_sanspos0_layer14of28.npz` | §8, M1 du jumeau, population sans la position initiale |
| `MyIA.AI.Notebooks/IIT/ICT-Series/scripts/analyse_m1_positions.py` | l'organe du §8 (met les deux populations en regard) |

Les traces de la **base** pour M2 (`traces/ict21_sae_qwen3-17b-base_layer14of28_trained.npz`)
ne sont pas re-produites : elles sont déjà dans le dépôt, produites par le
même organe sur les mêmes jeux, et la fiche les renvoyait déjà comme
référence publiée.

Les deux archives de fidélité du **jumeau** vivent dans `traces/jumeau/` : elles
sont mesurées en appariement `sibling` — le SAE appris sur la base, appliqué
au jumeau conversationnel — et ne sont donc pas des calibrations de backbone.
Le registre des traces de calibration (`ict/sae_scales.py`) n'admet que les
traces d'un des sept backbones enregistrés ; les deux fichiers y ont donc été
déplacés **tels quels** (empreinte SHA-256 inchangée), comme les témoins le
sont dans `traces/temoin/`. Voir l'amendement n° 3 de la fiche de
pré-enregistrement.

**Rejouer le panneau** (CPU, ~2 s) :

```bash
python scripts/analyse_sondes_panneau.py \
  --base-traces traces/ict21_sae_qwen3-17b-base_layer14of28_trained.npz \
  --twin-traces traces/ict21_sae_qwen3-17b_layer14of28_trained.npz \
  --out runs/sondes_m2_panneau.json
```

---

## 7. Le suivi postérieur sur cas cachés (amendement n° 2, 31/12/2026)

**Ce que ce suivi est, et ce qu'il n'est pas.** Il applique le test gelé par
l'amendement n° 2 de
[`sondes-pre-enregistrement.md`](sondes-pre-enregistrement.md) — un test de
suivi **postérieur** sur une batterie choisie par une autre lane, indépendant
de la batterie de construction. Il **ne modifie aucun** des seuils ni aucune
des valeurs du §1 : les §1 à §6 sont la mesure scellée du 30/12 et restent
inchangés. En particulier, le bullet « rien sur un jeu caché (A5) » du §5 est
**daté du 30/12** : il décrivait la campagne à ce jour ; le présent §7 le
depasse, sans le réécrire.

**La batterie.** Fichier `runs/i2_cas_caches.json`, 23 836 octets, SHA-256
`56bb9aac2b76ee99cfd72d8ea290f4fe12d434492e43549b7b3b165813adb625` — l'empreinte
a été **relue avant la première lecture du contenu**, et le banc s'arrête si
elle diverge (`MyIA.AI.Notebooks/IIT/ICT-Series/scripts/analyse_sondes_panneau_caches.py`, fonction
`_verifier_empreinte`). 40 textes, 8 par jeu, clés `code_python`, `math`,
`prose_fr`, `dialogue`, `narrative_en` (aucun renommage).

**Le protocole, appliqué tel quel.** Mêmes modèles (base `Qwen/Qwen3-1.7B-Base`,
jumeau `Qwen/Qwen3-1.7B`), même SAE `Qwen/SAE-Res-Qwen3-1.7B-Base-W32K-L0_50`,
couche 14/28, `k = 50`, variante `trained`, mêmes organes. Position 0 exclue
sur chaque séquence ; agrégation pondérée par jeton (`mean_activation_by_set`
avec `skip=1`) ; **panneau de 64 repris tel quel** du rapport canonique, sans
reselection sur les textes cachés ; rho de Spearman contre une nulle de
1 000 permutations, graine 0 ; critère principal conjonctif : rho observé
strictement au-dessus du maximum de la nulle **et** au moins 32 des 64
features de même signe non nul dans les deux contrastes.

### 7.1 Les valeurs

| Paire | Rôle | rho observé | rho nulle (max) | p | Signes concordants | Comparables | Critère principal |
|---|---|---:|---:|---:|---:|---:|---|
| **`code_python` vs `prose_fr`** | primaire | **0,8700** | 0,3375 | 0,0010 | **36** | 38 / 64 | **franchi** |
| `dialogue` vs `narrative_en` | secondaire descriptive | 0,8798 | 0,4155 | 0,0010 | 28 | 29 / 64 | sans objet |
| `code_python` vs `math` | secondaire descriptive | 0,8411 | 0,3663 | 0,0010 | 29 | 32 / 64 | sans objet |

**Verdict.** Le critère principal est **franchi** : 0,8700 > 0,3375 (soit
`p = 0,0010`) et 36 signes non nuls concordants, pour un plancher de 32. Les
deux paires secondaires dépassent aussi leur maximum nul, mais leur accord de
signe (28 et 29) reste **sous le plancher de 32** : elles restent ce qu'elles
sont, des mesures descriptives, et le seuil de 32 ne leur est pas appliqué.

### 7.2 Lecture — ce que le suivi ajoute, et ce qu'il fait apparaître

**Le transfert de rang se confirme sur des textes indépendants.** Le rho de la
paire primaire est **plus élevé** que sur la batterie canonique (0,8700 contre
0,8072) alors que le texte n'a jamais été vu par la sélection du panneau : le
classement des 64 features scellées survit à un changement de contenu.

**L'accord de signe est en revanche plus faible, et il faut en dire la
raison.** Sur la batterie canonique, 61 des 62 features comparables gardaient
leur signe ; ici, 36 sur 38. L'écart ne vient pas d'un désaccord de signe : il
vient du **dénominateur**. Sur les textes cachés, seules **38 des 64**
features du panneau ont un contraste non nul dans les deux modèles — les 26
autres ont un contraste nul d'un côté ou de l'autre.

**La cause de ces 26 features n'est pas « le panneau a été choisi sur les
prompts canoniques ».** C'est que le panneau scellé est un **panneau de
premier jeton** : 54 features sur 64 portent plus de 90 % de leur masse sur la
seule position 0 (§3), et le suivi postérieur **retire** cette position. Les
features retenues par le panneau n'existent donc presque que là. Le §7.4 le
contrôle : avec le panneau **re-sélectionné sans premier jeton** (choisi sur
la seule batterie canonique), 48 à 52 features parlent sur ces mêmes textes
cachés.

Le plancher de 32 reste franchi (36), mais il l'est **avec une marge plus
étroite**, et sur un support plus étroit : c'est la donnée honnête du suivi.

**Ce que le suivi ne dit pas.** Il ne mesure que M2, pas M1/FVU ni M3 ; il
porte sur 40 textes, pas sur une population ; la nulle permute les features,
comme C2, donc ce n'est pas un intervalle de confiance. Il dit qu'à 1,7 B, sur
une batterie **de contenu indépendant**, le profil appris sur la base reste
lu comme le même contraste par le jumeau — ce qui était la question posée.

### 7.3 Les commandes

Extraction (deux lancements successifs, GPU 2 de `myia-ai-01`, carte désignée
par UUID `GPU-b2d7d542-280b-79f8-2d92-56e57409784d`, sous
`scripts/ci/run_guarded.py` ; réservation `held`/`released` publiée sur
`ops/gpu-ledger`) :

```text
# base
python scripts/extract_sae_traces.py --model Qwen/Qwen3-1.7B-Base \
  --sae-repo Qwen/SAE-Res-Qwen3-1.7B-Base-W32K-L0_50 --layer-frac 0.5 \
  --stage full --variant trained --prompts-json runs/i2_cas_caches.json \
  --prefix ict51_caches --out-dir traces

# jumeau (le SAE a été appris sur la base : le mode « sibling » est demandé)
python scripts/extract_sae_traces.py --model Qwen/Qwen3-1.7B \
  --sae-repo Qwen/SAE-Res-Qwen3-1.7B-Base-W32K-L0_50 --layer-frac 0.5 \
  --stage full --variant trained --allow-sibling \
  --prompts-json runs/i2_cas_caches.json --prefix ict51_caches --out-dir traces
```

Analyse (CPU, quelques secondes) :

```bash
python scripts/analyse_sondes_panneau_caches.py \
  --prompts runs/i2_cas_caches.json \
  --base-traces traces/ict51_caches_qwen3-17b-base_layer14of28_trained.npz \
  --twin-traces traces/ict51_caches_qwen3-17b_layer14of28_trained.npz \
  --sealed-panel runs/sondes_m2_panneau.json \
  --out runs/sondes_m2_panneau_caches.json
```

Les deux extractions ont rendu 6 321 jetons, L0 moyen 50, et le banc revérifie
à la source le compte de jetons, l'égalité jeton pour jeton des deux modèles
et les métadonnées des traces (couche 14/28, `k = 50`, variante `trained`,
8 prompts par jeu).

### 7.4 L'analyse postérieure : le panneau sans premier jeton, appliqué aux cas cachés

**Ce que c'est.** Une analyse **postérieure**, qui ne modifie ni le critère
gelé, ni les seuils, ni les valeurs du §1. Elle applique aux cas cachés le
panneau **re-sélectionné sans la position initiale** que le §3 avait déjà
calculé sur la seule batterie canonique
(`posthoc.sans_premier_jeton.panel_sans_premier_jeton`, 64 features,
13 communes avec le panneau publié). Aucune feature n'est choisie sur les
textes cachés : le panneau reste une décision de la base, prise ailleurs.

**Deux mesures.** La première met la base et le jumeau sur les **mêmes**
textes cachés ; la seconde croise deux batteries — le contraste de la base
sur les textes **canoniques**, le contraste du jumeau sur les textes
**cachés**. C'est la seconde qui porte la question de #35181 : ce que la
lentille a appris sur des textes se retrouve-t-il chez le jumeau, sur des
textes choisis par une autre lane ?

| Paire | Même batterie (cachés / cachés) | Nulle | Base canonique → jumeau caché | Nulle |
|---|---:|---:|---:|---:|
| `code_python` vs `prose_fr` | **0,9396** (47 / 49) | 0,3985 | **0,8254** (45 / 48) | 0,3982 |
| `dialogue` vs `narrative_en` | 0,9195 (35 / 37) | 0,3645 | 0,9275 (36 / 37) | 0,4109 |
| `code_python` vs `math` | 0,9775 (51 / 52) | 0,3556 | 0,8061 (44 / 51) | 0,4056 |

Les parenthèses donnent l'accord de signe non nul ; chaque colonne a sa propre
nulle (1 000 permutations, graine 0), dont le maximum va de 0,3556 à 0,4109
selon la paire et la colonne — **en dessous des six rho observés**.

**Lecture.** Sur les textes cachés, le panneau **sans** premier jeton se
transpose : les trois rho dépassent leur maximum de nulle, avec des accords
de signe de 35 à 51 features selon la paire. Le résultat le plus fort est la
seconde colonne : **ce que la base a appris sur la batterie canonique se
retrouve chez le jumeau sur une batterie inconnue** (0,825 / 0,928 / 0,806),
à un accord de signe de 36 à 45 features. C'est la question de l'issue, et
elle reçoit une réponse positive sur les trois paires.

**Ce que cela ne change pas.** Le critère gelé du §7.1 reste mesuré sur le
panneau scellé ; ces valeurs sont **postérieures** et plus fortes, mais elles
ne remplacent pas le test d'amendement n° 2 : elles en expliquent le
dénominateur étroit. Un panneau choisi sans le premier jeton **n'est pas** le
panneau scellé, et le §7.1 reste la mesure de référence.

**Les commandes** (CPU, quelques secondes) :

```bash
python scripts/analyse_sondes_panneau_caches_posthoc.py \
  --prompts runs/i2_cas_caches.json \
  --base-traces-canoniques traces/ict21_sae_qwen3-17b-base_layer14of28_trained.npz \
  --twin-traces-canoniques traces/ict21_sae_qwen3-17b_layer14of28_trained.npz \
  --base-traces-caches traces/ict51_caches_qwen3-17b-base_layer14of28_trained.npz \
  --twin-traces-caches traces/ict51_caches_qwen3-17b_layer14of28_trained.npz \
  --rapport-canonique runs/sondes_m2_panneau.json \
  --out runs/sondes_m2_panneau_caches_posthoc.json
```

L'empreinte de la batterie cachée est relue **avant** toute lecture, par le
même code que le banc gelé (`analyse_sondes_panneau_caches._verifier_empreinte`).

**Le contrôle indépendant du 31/12 (lane `myia-ai-01:CoursIA-2`).** Le même
organe, rejoué **depuis les archives de traces** — et non depuis le rapport
déjà produit — rend les six rho **au chiffre près**, signe concordant compris :

| Paire | Mesure | rho reproduit | Accord de signe | Nulle reproduite |
|---|---|---:|---:|---:|
| `code_python` vs `prose_fr` | cachés / cachés | 0,9396 | 47 / 49 | 0,3985 |
| `code_python` vs `prose_fr` | canonique → caché | 0,8254 | 45 / 48 | 0,3982 |
| `dialogue` vs `narrative_en` | cachés / cachés | 0,9195 | 35 / 37 | 0,3645 |
| `dialogue` vs `narrative_en` | canonique → caché | 0,9275 | 36 / 37 | 0,4109 |
| `code_python` vs `math` | cachés / cachés | 0,9775 | 51 / 52 | 0,3556 |
| `code_python` vs `math` | canonique → caché | 0,8061 | 44 / 51 | 0,4056 |

Les six dépassent leur maximum de nulle (1 000 permutations, graine 0, panneau
de 64 features dont 13 communes avec le panneau publié). Les **empreintes des
entrées** relues par ce contrôle :

| Entrée | sha256 |
|---|---|
| `runs/i2_cas_caches.json` (batterie cachée) | `56bb9aac2b76ee99cfd72d8ea290f4fe12d434492e43549b7b3b165813adb625` |
| `traces/ict21_sae_qwen3-17b-base_layer14of28_trained.npz` | `b3ea0120ad5b484a6ef50fa62cff587d03fb20125c27f1113f4aa23d08963b01` |
| `traces/ict21_sae_qwen3-17b_layer14of28_trained.npz` | `28e4c6d09d57925a074517cb754f98b3714dd4524920546a27f128892d16fa85` |
| `traces/ict51_caches_qwen3-17b-base_layer14of28_trained.npz` | `3c03800da14c3d00ab09fb67615cfe3203b361d087fad3980e94acc43b7ea736` |
| `traces/ict51_caches_qwen3-17b_layer14of28_trained.npz` | `c6726852156c2589c076b1461d79ab8a74ddff90b939704a6512558e10ebac35` |
| `runs/sondes_m2_panneau.json` (rapport canonique) | `139ea5f79aa4de4e3a79a4601272ce942abdb4c8fdd4e0e772f26f312df5a85a` |

Ce contrôle ne modifie **aucune** mesure scellée et **aucun** seuil : il
établit que le §7.4 se rejoue depuis ses sources, et non seulement depuis le
rapport qu'il a produit.

---

## 8. M1 — la fidélité sans la position initiale (mesure postérieure, 31/12/2026)

**Pourquoi cette mesure.** Le §3 a établi que le premier jeton de chaque
texte porte une **activation massive** (Sun, Chen, Kolter et Liu, *Massive
Activations in Large Language Models*, COLM 2024, arXiv 2402.17762) : il
domine la norme du signal, donc la variance que le SAE doit expliquer. La
FVU du §2 — 0,6855 pour la base, 0,7104 pour le jumeau — compte ces premiers
jetons. La question est alors : **que vaut la fidélité sur les positions
ordinaires ?** Elle demandait une nouvelle extraction : les archives
commitées ne portent ni activations cachées, ni reconstructions, ni résidus
par jeton.

**La mesure.** Les deux modèles ont été ré-extraits sur la **même** batterie
canonique (`PROMPT_SETS`), et chaque extraction a produit **deux
populations** : tous les jetons, et les mêmes jetons **sans la position
initiale de chaque texte**. Le plan est interne au run — aucune reconstruction
d'une population à partir de l'autre.

| Modèle | FVU tous jetons | FVU **sans** la position initiale | Jetons | Variance expliquée (tous → sans) |
|---|---:|---:|---:|---:|
| Base | 0,6855 (scellée) · **0,685** (ce run) | **0,2930** | 2 759 → 2 739 | 31,5 % → **70,7 %** |
| Jumeau | 0,7104 | **0,3811** | 2 759 → 2 739 | 29,0 % → **61,9 %** |

Les deux archives portent, pour chaque population, les **deux sommes** : le
résidu (`sse_residual`, somme des carrés de H − R) et la variance totale
(`ssq_total`, somme des carrés de H − H̄). C'est ce couple — et non un rapport
de FVU approché — qui donne la part exacte de la variance inexpliquée portée
par les vingt premiers jetons ; le §5.3 du carnet l'affiche, calculé sur
l'archive.

**Deux valeurs pour la base, et pourquoi.** La valeur **scellée** de la base
(0,6855 — FVU 522,005148, 31 889 features mortes) vient de l'exécution
d'origine de l'archive `traces/calib_fidelity_qwen3-1-7b-base_layer14of28.npz`
(PR #12938) ; la valeur **de ce run** (0,685 — FVU 521,811432, 31 890
features mortes) est celle que porte l'artefact `..._base_sanspos0_...npz`
livré ici, sur la population « tous jetons » de la même passe. L'écart est
petit mais **non nul** : 0,04 % sur la MSE, une feature sur le compte des
mortes, et le FVU arrondi au 4ᵉ chiffre. Il n'est pas dû à un seuil, ni à un
jeu de prompts différent (2 759 jetons dans les deux cas, mêmes 5 jeux) :
l'archive d'origine a été produite **avant** que l'organe n'écrive le bloc
`pairing` dans sa meta (PR #35380) et n'a pas été rejouée depuis.

**La re-mesure indépendante du 31/12 (04:05Z, carte 2 de `myia-ai-01`).** Le
même organe, exécuté une seconde fois sur la même carte et le même commit, rend
**les chiffres de l'artefact de ce run au chiffre près** : FVU 0,685, MSE
521,811432, 31 890 features mortes, 2 759 jetons, en **23,7 s** de mur. La
valeur de ce run est donc reproductible ; la valeur scellée, elle, n'est pas
rejouable par l'organe d'aujourd'hui — d'où les deux chiffres affichés, et
l'écart de 0,04 % qu'il ne faut pas confondre avec un effet de la population.

```text
python scripts/extract_sae_fidelity.py --model Qwen/Qwen3-1.7B-Base \
  --sae-repo Qwen/SAE-Res-Qwen3-1.7B-Base-W32K-L0_50 --layer 14 \
  --out-dir traces
[set] code_python: {'n_tokens': 625, 'reconstruction_mse': 397.605419, 'fvu': 0.6848, 'l0_measured': 50.0}
[out] traces/calib_fidelity_qwen3-1-7b-base_layer14of28.npz (0.3 Mo)
[done] 23.7s
```

La variance expliquée est **inchangée** dans les deux lectures : 1 − 0,6855 =
0,3145 et 1 − 0,685 = 0,315, soit 31,5 % dans les deux cas ; les 70,7 % et les
61,9 % du tableau sont ceux de la population sans premier jeton, qui ne bouge
pas. Aucun verdict du §1 n'est déplacé par cette distinction.

FVU par jeu, sans la position initiale — base : `code_python` 0,2995 ·
`prose_fr` 0,3103 · `dialogue` 0,3205 · `math` 0,3336 · `narrative_en` 0,3222 ;
jumeau : 0,3719 · 0,3961 · 0,4241 · 0,4150 · 0,4468.

**Lecture.** Retirer 20 jetons sur 2 759 — **un par texte** — fait tomber la
FVU de 0,685 à 0,2930 pour la base (0,6855 sur l'archive scellée), et de
0,7104 à 0,3811 pour le jumeau. Les deux sommes le disent plus précisément :
**99,4 %** de la variance inexpliquée de la base et **99,3 %** de celle du
jumeau étaient portées par ces vingt jetons ; il n'en reste que **1,36 %** et
**1,24 %** de la variance totale. Le SAE explique 70,7 % de la variance du
signal ordinaire de la base, contre 31,5 % quand on y laisse la tête de chaque
texte.

**Ce que cela dit du verdict C1(a).** L'écart entre les deux modèles
**grandit** quand on retire la position initiale : +0,0249 de FVU sur la
population scellée, **+0,0881** sur la population sans premier jeton (0,3811
contre 0,2930). Le seuil scellé « `fvu_jumeau ≤ fvu_base + 0,05` » reste
franchi sur la population scellée — **il ne le serait pas** sur la population
sans premier jeton. Ce constat est **postérieur** et ne modifie aucun
verdict : il indique que l'écart entre base et jumeau est lui aussi
sensible à la position initiale, et que le critère C1(a) doit être lu comme
un résultat **de la population scellée**, non comme une propriété du couple
de modèles. C'est le même mécanisme que celui qui renverse le verdict
d'ICT-21 (8 B), décrit dans #8236.

**Les commandes.** Extraction (GPU 2 de `myia-ai-01`, carte désignée par UUID
`GPU-b2d7d542-280b-79f8-2d92-56e57409784d`, sous `scripts/ci/run_guarded.py`
; réservation `held`/`released` publiée sur `ops/gpu-ledger`) :

```text
# base
python scripts/extract_sae_fidelity.py --model Qwen/Qwen3-1.7B-Base \
  --sae-repo Qwen/SAE-Res-Qwen3-1.7B-Base-W32K-L0_50 --layer-frac 0.5 \
  --variant-tag sanspos0 --out-dir traces

# jumeau (le SAE a été appris sur la base : la lignee doit être declaree)
python scripts/extract_sae_fidelity.py --model Qwen/Qwen3-1.7B \
  --sae-repo Qwen/SAE-Res-Qwen3-1.7B-Base-W32K-L0_50 --layer-frac 0.5 \
  --variant-tag sanspos0 --allow-sibling --out-dir traces/jumeau
```

Analyse (CPU, quelques secondes) :

```bash
python scripts/analyse_m1_positions.py \
  --base-trace traces/calib_fidelity_qwen3-1-7b-base_sanspos0_layer14of28.npz \
  --twin-trace traces/jumeau/calib_fidelity_qwen3-1-7b_sanspos0_layer14of28.npz
```

**Ce que la mesure ne dit pas.** Elle porte sur la seule batterie
canonique, à 1,7 B, sur une couche (14/28) et un SAE (`l0 = 50`) donnés. Le
témoin « reconstruction constante » n'a pas été rejoué sur la population sans
premier jeton, et n'a pas besoin de l'être : par construction, la meilleure
reconstruction constante d'une population est la moyenne de son signal, et
son FVU y vaut 1 — les valeurs mesurées, 0,2930 et 0,3811, lui sont donc
strictement supérieures, par définition et non par une mesure séparée.
La mesure est **postérieure** : elle ne modifie ni le §1, ni le §2, ni aucun
seuil.
