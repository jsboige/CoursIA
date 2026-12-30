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
- **Date des mesures** : 30/12/2026, de 21:57:58Z à 23:11:10Z.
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
| **C1(a)** | `fvu_jumeau ≤ fvu_base + 0,05` | 0,7104 ≤ 0,7355 | **franchi** (marge 0,0251) |
| **C1(b)** | `l0_measured = 50` | 50,0 | **franchi** |
| **C1 — ampleur** | `fvu_jumeau < 0,7704` (FVU de la base à la couche 7) | 0,7104 | **franchi** |
| **C1 — témoin 1** | reconstruction constante : FVU ≈ 1 | 1,0090 | **conforme** |
| **C1 — témoin 2** | décodeur permuté : FVU ≈ 1 | 2,0429 | **conforme** (pires que la constante) |
| **C2** | rho strictement au-dessus du maximum de la nulle (1 000 permutations, graine 0) | 0,8072 > 0,3755, p = 0,0010 | **franchi** |
| **C2 — plancher de signes** | au moins 32 / 64 gardent leur signe | 61 / 62 comparables | **franchi** |
| **C3** | part divergente ≤ 2 % | 0,83 % | **franchi** |
| **A4** | les mots seuls ne doivent pas reproduire le classement | rho lexical 0,1286 contre rho d'activation 0,8072 | **non déclenché** |
| **A5** | cas cachés publiés avant la première mesure | **aucun cas caché : la désignation n'a pas été faite** | **déclenché** |

La clause « ce qui réfute » de la fiche, pour M1 (C1(a) franchi, C1(b)
franchi, FVU du jumeau sous 0,7704), s'applique : **le transfert de fidélité
est établi pour cette lentille, à cette taille**.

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

**Réserve de mesure, à ne pas perdre de vue.** 97,48 % des features du code
ne s'activent sur **aucun** des 2 759 tokens de la campagne (97,32 % sur la
base). Le code est saturé : le top-50 n'a pas plus de slots que la release
n'en prévoit, et une grande partie du dictionnaire reste muette. Ce n'est pas
une réserve sur la transplantation du SAE au jumeau ; c'est une réserve sur ce
qu'un SAE top-k à 50 peut montrer sur un contexte long. Un SAE plus large
(l0 > 50) n'est pas dans le périmètre de cette campagne.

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

**Le témoin lexical (A4).** Le témoin 3 du protocole demande ce que **les
mots seuls** portent : un sac de mots, sans aucune magnitude d'activation.
Le profil lexical du panneau (écart de fréquence de mots, moyen sur les
positions où la feature s'active) a un rho de **0,1286** avec le profil
d'activation de la base, contre **0,8072** pour l'activation. **A4 ne se
déclenche pas** : ce que le panneau mesure n'est pas dans le texte. C'est le
point le plus important du banc — un rho de 0,8 obtenu par une différence
lexicale n'aurait rien dit des états.

---

## 4. M3 — le contrôle de relecture

Cinq prompts (un par jeu), 96 tokens générés par prompt, 480 positions
générées comparées.

| Cas | Positions | Divergentes | Part |
|---|---:|---:|---:|
| Paire appariée | 480 | 4 | **0,83 %** (plafond 2 %) |
| Témoin « texte étranger » | 96 | 96 | **100 %** |

Verdict de l'instrument : `TEMOINS_CONSISTANTS`. Le moteur relit bien l'agent
qu'il expose, et l'instrument distingue bien une relecture fidèle d'une
relecture qui n'a plus le sens.

---

## 5. Ce que la campagne dit, et ce qu'elle ne dit pas

**Elle dit.** À cette taille (1,7 B), un SAE appris sur `Qwen3-1.7B-Base`
**transfère** à son jumeau conversationnel : il reconstruit ses états presque
aussi bien (C1), il y porte **les mêmes distinctions** (C2), sur deux paires de
régime supplémentaires, et ce classement ne se réduit pas à une différence de
mots (A4). Le contrôle de relecture est passé (C3).

**Elle ne dit pas.**

- **Rien sur nos agents** (A1) : ni `qwen2.5:7b`, ni Qwen 4 35B-A3B. La
  taille, la famille et le mode de service diffèrent. La formule de sortie
  reste « la lentille se transfère-t-elle de la base à son jumeau, **à cette
  taille** ».
- **Rien sur un jeu caché** (A5) : la désignation de la lane qui choisit les
  cas cachés n'a pas été faite, aucun fichier de cas cachés n'a été fourni,
  et la campagne porte sur la seule batterie canonique. Le mot « caché » n'a
  qu'un sens quand une autre lane choisit les cas ; ici, il n'y en a pas.
- **Rien sur un SAE à `l0 > 50`** : la saturation du code (97,48 % de
  features muettes) est un fait de la release, pas une mesure de transfert.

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
| `traces/calib_fidelity_qwen3-1-7b_layer14of28.npz` | M1, jumeau |
| `traces/calib_fidelity_qwen3-1-7b-base_layer14of28.npz` | M1, base (déjà dans le dépôt) |
| `traces/temoin/calib_fidelity_qwen3-1-7b_temoin_constant_layer14of28.npz` | M1, témoin 1 |
| `traces/temoin/calib_fidelity_qwen3-1-7b_temoin_permute0_layer14of28.npz` | M1, témoin 2 (G = 0) |
| `traces/ict21_sae_qwen3-17b_layer14of28_trained.npz` | M2, traces sparse du jumeau |
| `runs/sondes_m2_panneau.json` | M2, panneau, contrastes, nulle, témoin lexical |
| `runs/reread_control_qwen3-1-7b.json` | M3, contrôle de relecture et témoins |
| `scripts/analyse_sondes_panneau.py` | l'organe du panneau (appelle les organes natifs de la série) |

Les traces de la **base** pour M2 (`traces/ict21_sae_qwen3-17b-base_layer14of28_trained.npz`)
ne sont pas re-produites : elles sont déjà dans le dépôt, produites par le
même organe sur les mêmes jeux, et la fiche les renvoyait déjà comme
référence publiée.

**Rejouer le panneau** (CPU, ~2 s) :

```bash
python scripts/analyse_sondes_panneau.py \
  --base-traces traces/ict21_sae_qwen3-17b-base_layer14of28_trained.npz \
  --twin-traces traces/ict21_sae_qwen3-17b_layer14of28_trained.npz \
  --out runs/sondes_m2_panneau.json
```
