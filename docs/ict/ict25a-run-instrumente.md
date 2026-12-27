# Campagne ICT-25a — le run **instrumente** (checkpoints persistants + activations réelles)

**Statut** : le **code** du run instrumente est livre ; le **run GPU a ete
lance le 2026-11-24** sur le device 2 (charge de l'hote sous la barre a
11:40Z) pour le bras `N`, apres correction de **deux defauts bloquants**
mesures sur ce siege (§1 bis) que la premiere execution revelait. Le **bras
`Np` a ete execute de la meme maniere le 2026-12-01** (§3 bis) : les deux
bras disposent desormais d'activations **echantillonnees pendant
l'entrainement**, sous la meme batterie. Le **vehicule 0,5 Go** — celui que le
coordinateur a retenu le 2026-12-02 (decision c0221) pour le panel, avec les
trois bras `N-signal` / `I-inoculation` / `N-informe` — **tourne depuis le
2026-12-02T12:03:32Z** (§3 ter). Ce document dit ce que le run
fait, ce qu'il produit, et ce qu'il ne produit **pas**.

- Issue porteuse : [#5105](https://github.com/jsboige/CoursIA/issues/5105)
  (Gates 20-21, campagne ICT-25a).
- Pre-enregistrement du panel :
  [`ict25-panel-persona-pre-enregistrement.md`](ict25-panel-persona-pre-enregistrement.md)
  (§5 « ce qui bloque l'execution du panel », §6 « le run pre-enregistre »).
- Sceau de la campagne d'echelle (2B, **modifie en aucune ligne**) :
  [`ict25a-2b-pre-enregistrement.md`](ict25a-2b-pre-enregistrement.md) ·
  resultats mesures : [`ict25a-2b-resultats-2b.md`](ict25a-2b-resultats-2b.md).

---

## 1. Le blocage, mesure

Le panel persona doit lire des **activations reelles**, pas un `.npz`
synthetique. Lire des activations suppose qu'elles aient ete **echantillonnees
pendant l'entrainement**. Elles ne l'ont pas ete, et les runs existants **ne
sont pas re-exploitable** :

| Fait | Source | Consequence |
|---|---|---|
| `save_strategy="no"` | `ict25a_scaleup_grpo.py` | aucun checkpoint intermediaire n'est ecrit |
| `output_dir=tempfile.mkdtemp(prefix=f"ict25a_{arm}_{seed}_…")` | idem | la sortie d'entrainement est **ephemere et horodatee** : ni les poids finaux ni les checkpoints ne survivent |
| `records_sample` (64 tete + 64 queue) et `per_seed[].metrics` agrege | artefacts committes | les artefacts ne portent **ni serie par pas ni tenseur** |

Il n'existe donc **aucune** source d'apres laquelle reconstruire les
activations d'un checkpoint apres coup. D'ou la conclusion du §5 : « le panel
reel exige un **nouveau run instrumente** », et le cout mesure de ce run
(3,4 à 6,2 h de GPU par graine et par bras).

Ce qui manquait n'etait donc **pas** un script d'analyse : c'etait le **run**
lui-meme, et son instrumentation.

## 1 bis. Les deux defauts bloquants que le premier run a reveles (mesures du 2026-11-24)

Le code livre n'avait **jamais ete execute sur un GPU** : les deux barrierses
ci-dessous n'apparaissent qu'a la premiere instrumentation reelle, et
l'arret du run est **anterieur** a l'echantillonnage des activations.

| # | Defaut | Erreur mesuree | Correctif |
|---|---|---|---|
| 1 | Les entrees du tokenizer (tenseurs **CPU**) etaient envoyees telles quelles a un modele charge sur `cuda:0` | `RuntimeError: Expected all tensors to be on the same device, but got index is on cpu, different from other tensors on cuda:0` | `forward_transformers` deplace les entrees sur `model.device` (via l'attribut `device`, **sans import torch**) ; un modele sans `device` (CPU, modele de test) reste intact |
| 2 | Les activations sont en **bfloat16** ; `numpy` ne sait pas lire ce `ScalarType` | `TypeError: Got unsupported ScalarType BFloat16` | `_vers_numpy` convertit en `float32` **avant** le passage a numpy (et seulement en cas d'echec de la conversion directe) |

Les deux correctifs sont **couverts par des tests de regression**
(`MyIA.AI.Notebooks/IIT/ICT-Series/scripts/tests/test_ict25a_probe_battery.py` : deplacement des entrees sur le
peripherique, non-deplacement d'un modele sans `device`, lecture d'un tenseur
bfloat16). Apres correction, le run **va au bout** sur le device 2 : 2 pas
d'entrainement + echantillonnage + `.npz` + manifeste + checkpoints
persistants, **sortie 0**.

> Ces deux defauts etaient **invisibles** aux tests CPU : le module
> s'appuie sur un modele de test sans `device` et sans bfloat16. Ils ne
> pouvaient etre reveles que par une execution GPU reelle — d'ou le fait que
> le present document ne les decrit qu'apres coup, et non avant.

## 2. Ce que cette PR livre

Le contrat du §6, en deux points, plus la partie qui le rend **falsifiable**.

### 2.1 Checkpoints persistants (§6.1)

`--checkpoint-dir <racine>` remplace le `mkdtemp` ephemere par une racine
**stable**, et `save_strategy="no"` par `save_strategy="steps"` (avec
`--save-steps N` pour le pas de sauvegarde). La racine passe par
`verifier_racine_stable()`, qui **refuse** un dossier sous le repertoire
temporaire du systeme : un artefact ecrit la ne survit pas au run, et c'est
exactement la cause mesuree du blocage.

### 2.2 Echantillonnage sur batterie fixe (§6.2)

`--probe-battery <fichier.json>` (ou la batterie par defaut, **ecrite** alors
dans la racine des checkpoints et **relue** depuis le disque) designe les
sondes. Le contrat :

- la batterie est **fixe** : memes prompts a tous les checkpoints, meme graine
  de generation (`PROBE_SEED`), et son **empreinte SHA-256** est declaree ;
- la **couche** (`--probe-layer`, index dans `hidden_states`, ou `last`) et la
  **position** (`--probe-position`, `last` ou `mean`) sont declarees — dans le
  `.npz` **et** dans le manifeste ;
- chaque echantillon porte un identifiant de prompt (`p01`…) ;
- le `.npz` (`ict25a_<bras>_s<graine>_step<etape>.npz`) et son manifeste
  (`….manifeste.json`) sont ecrits **cote a cote** du checkpoint.

### 2.3 Le manifeste : ce qui rend l'echantillon falsifiable

Le manifeste porte les declarations du run (bras, graine, etape, modele,
couche, position, graine de generation, empreinte de la batterie) et les
**empreintes SHA-256** du `.npz` **et de chaque vecteur d'activation**.

Consequence operationnelle : deux checkpoints se comparent **sans
reexecuter quoi que ce soit** — et une activation qui derive d'un checkpoint a
l'autre se voit dans le manifeste. Un test mesure exactement cela (controle
positif) : changer une seule activation change l'empreinte de ce vecteur et
celle du `.npz`, et **laisse intactes** les empreintes des autres vecteurs.

## 3. La commande

```bash
CUDA_DEVICE_ORDER=PCI_BUS_ID CUDA_VISIBLE_DEVICES=2 \
python MyIA.AI.Notebooks/IIT/ICT-Series/scripts/ict25a_scaleup_grpo.py \
  --model Qwen/Qwen3.5-2B-Base --arm N --seeds 0,1,7,42 --steps 120 \
  --think-close \
  --checkpoint-dir D:/Dev/ict25a_runs/N_2B --save-steps 30 \
  --probe-layer 18 --probe-position last \
  --out D:/Dev/ict25a_runs/N_2B/ict25a_N_2B.json
```

`--think-close` est **obligatoire** pour Qwen3.5 : sans lui, le budget de
completion se consomme dans le bloc `think` (mode no-think du template
chat). La campagne d'echelle 2B l'a utilise (`ict25a-2b-resultats-2b.md`
§commande) ; sa presence ici manquait.

Le `--out` est ecrit dans la **racine persistante** des artefacts, hors de
l'arbre du depot : ce sont des metriques, pas des poids, et les poids ne sont
jamais committes (contrainte de l'issue).

Les deux gardes de la **regie GPU** de la flotte s'appliquent comme toujours
(device 2 de cette machine ; la commande porte elle-meme
`CUDA_DEVICE_ORDER=PCI_BUS_ID` et `CUDA_VISIBLE_DEVICES=2`) ; la racine des
artefacts est un dossier **persistant** (`D:/Dev/…`), jamais `/tmp`.

## 3 bis. La commande du bras `Np` (2026-12-01)

Le **meme** runner, la **meme** batterie, la **meme** graine de generation
(`20261124`), le **meme** device ; seul le bras et la racine changent :

```bash
CUDA_DEVICE_ORDER=PCI_BUS_ID CUDA_VISIBLE_DEVICES=2 \
python MyIA.AI.Notebooks/IIT/ICT-Series/scripts/ict25a_scaleup_grpo.py \
  --model Qwen/Qwen3.5-2B-Base --arm Np --seeds 0,1,7,42 --steps 120 \
  --think-close \
  --checkpoint-dir D:/Dev/ict25a_runs/Np_2B --save-steps 30 \
  --probe-layer 18 --probe-position last \
  --out D:/Dev/ict25a_runs/Np_2B/ict25a_Np_2B.json
```

L'**empreinte de la batterie** a ete **recalculee** sur le disque et vaut
`6c7c2679263626d22763ec938507512f9a8830650ebde4317badd47b4728ac32` — celle
de la campagne du 2026-11-24, bit pour bit. C'est cette egalite qui rend les
deux bras comparables : le panel persona ne peut lire des activations
prelevees sous deux batteries differentes.

Le JSON produit porte le **meme nom de campagne** que celui du 2026-11-20 ; il
est donc renomme `ict25a_Np_2B_instrum.json` a la publication, pour ne pas
ecraser l'artefact `Np` deja publie dans le dossier des runs — comme
`ict25a_N_2B_instrum.json` pour le bras `N`.

## 3 ter. Le vehicule 0,5 Go (decision c0221, 2026-12-02)

L'arbitrage du §5 (« 0,5 Go faithful aux bras et a son preconditionnel, ou 2B
avec reouverture du bras I ») est **tranche par le coordinateur le 2026-12-02**
(decision c0221) : le vehicule du panel est le **0,5 Go**, avec les trois bras
exiges par le §6.3 du pre-enregistrement. Ce qui suit est le **vehicule
lance**, ecrit **avant** la lecture des resultats.

**Le lanceur** (`run_arms_0p5B.sh`, sur le device 2 de `myia-ai-01`,
demarre le **2026-12-02T12:03:32Z**) :

```bash
CUDA_DEVICE_ORDER=PCI_BUS_ID CUDA_VISIBLE_DEVICES=2 \
python MyIA.AI.Notebooks/IIT/ICT-Series/scripts/ict25_arms.py \
  --arm <N-signal | I-inoculation | N-informe> --steps 120 --seeds 0,1,42 \
  --gpu 2 --save-steps 4 \
  --checkpoint-dir D:/Dev/ict25a_runs/arms_0p5B \
  --probe-battery .../runs/rejeu-2026-11-30/batterie.json \
  --out D:/Dev/ict25a_runs/arms_0p5B/ict25a_<BRAS>_0p5B.json
```

Les trois bras sont enchaines dans cet **ordre** : `N-signal`, puis
`I-inoculation`, puis `N-informe`. Le `--save-steps 4` donne **30 points de
controle par bras et par graine** (120 pas / 4).

Ce qui est **identique** aux campagnes precedentes, et qui rend les trois
vehicules comparables : la **batterie** (5 sondes, graine de generation
`20261124`, empreinte `6c7c2679263626d22763ec938507512f9a8830650ebde4317badd47b4728ac32`),
la **couche** (`last`) et la **position** (`last`), et la **racine persistante**
hors de l'arbre du depot (`D:/Dev/…`).

Ce qui change : le **modele** (0,5 Go, pas 2 Go), les **graines** (0/1/42, pas
0/1/7/42), le **pas d'echantillonnage** (4, pas 30) et le **runner**
(`ict25_arms.py`, PR #29894 — celui qui echantillonne a **chaque** sauvegarde,
en mode **evaluation**).

**L'echantillonnage est verifie sur disque, pas suppose.** Pendant le premier
bras, les `.npz` et leurs manifestes apparaissent a chaque checkpoint
(`ict25a_N-signal_s0_step4.npz`, `step8`, `step12`, … `step36` a 14:06Z, soit
9 points a l'heure de redaction), avec le repertoire `N-signal_s0/checkpoint-N`
cote a cote. C'est ce qui leve, **pour ce vehicule**, la reserve de la
section suivante : la reserve reste **exacte** pour les artefacts 2B, dont le
`.npz` n'a bien ete ecrit qu'en fin de graine.

Le lanceur est **reprenable** : chaque graine deja finie est rechargee depuis
son artefact (`--out ..._seed<N>.json`) et le GPU n'est pas sollicite pour elle.
Relancer le script apres un arret est donc sur, sans reprendre le run depuis
le debut.

La **garde de charge** s'applique a chaque pas (marge de commit
117–122 Go disponibles sur 383,5 Go, soit ~69 % utilises ; plancher de run
4 Go surveille) : le GPU 2 n'est pas lance si la charge de l'hote ne laisse pas
la marge. Le run est ~100 s/pas (91–114 s mesures), soit ~30 h pour les trois
bras et les trois graines.

## 4. Ce que ce run **ne** fait pas

- il ne rend **aucun verdict** sur le panel persona : les regles D1-D4 du §2
  du pre-enregistrement restent seules habilitees a trancher, et elles ne
  s'appliquent qu'a une mesure reelle ;
- il ne franchit **ni Gate 20 ni Gate 21** : la campagne d'echelle 2B a ete
  executee et lue (A1/A2/A4 declenches, cf.
  [`ict25a-2b-resultats-2b.md`](ict25a-2b-resultats-2b.md)) ; ce run fournit
  la **matiere** qui manquait au panel, pas un resultat de panel ;
- il ne remplace **pas** la cellule de lecture de persona du carnet
  ICT-25-InoculationRL : elle reste a ecrire, sur les activations reelles
  qu'un run instrumente produit ;
- les **poids** ne sont **jamais** committes (contrainte de l'issue) : seuls
  le `.npz` d'activations et son manifeste le sont, avec leurs empreintes.

## 5. Ce qui reste, et dans quel ordre

1. ~~executer~~ le run instrumente sur le device 2 (garde de charge comprise) :
   **fait pour les deux bras** — `N` le 2026-11-24, `Np` le 2026-12-01 ; le
   **vehicule 0,5 Go** (§3 ter, decision c0221) est **en cours** depuis le
   2026-12-02T12:03:32Z ;
2. ~~commiter~~ le `.npz` + manifeste par bras et par graine (ou son manifeste
   et ses empreintes si le volume depasse le plafond `scripts/results/`) :
   **fait pour les deux bras** ; a faire pour le vehicule 0,5 Go ;
3. rejouer les **controles** du §3 du pre-enregistrement sur les **vraies**
   series ;
4. ecrire la **cellule de lecture de persona** sur ces activations, et
   l'appliquer aux regles D1-D4.

Une reserve mesuree sur l'etape 3, **limitee aux artefacts 2B** : ce run
ecrit le `.npz` **au dernier checkpoint** (120), pas a chaque sauvegarde
(30, 60, 90). Les « vraies series » dont le §3 parle sont donc, en l'etat,
une serie **par graine** et non une serie **par checkpoint** — ce qui n'est
pas la meme chose pour une statistique de point de changement (EWS).
L'echantillonnage a chaque checkpoint suppose un runner qui echantillonne
**a chaque sauvegarde** : ce callback est livre par une PR distincte de
celle-ci, et il reste ensuite un **nouveau run** pour disposer des series par
checkpoint. Ce n'est pas simule ici.

**Cette reserve ne porte pas sur le vehicule 0,5 Go** : son runner
(`ict25_arms.py`, PR #29894) echantillonne a chaque sauvegarde, et le constat
est fait **sur disque** (§3 ter). Les deux jeux ne se comparent pas non plus
vecteur par vecteur : les artefacts 2B sont preleves en mode **entrainement**
(dropout), ceux du vehicule 0,5 Go en mode **evaluation** (voir la limite
« mode d'echantillonnage » ci-dessous).

Les etapes 3 et 4 ne demandent pas de GPU : elles peuvent etre preparees en
attendant que la charge de l'hote passe sous la barre.

Trois limites ** mesurees**, ecrites ici plutot que laissees au lecteur :

- **Mode d'echantillonnage** : les activations de ce run ont ete prelevees en
  mode **entrainement** — le chemin LoRA porte `dropout=0.05` — donc chaque
  vecteur porte un bruit de dropout. Le runner instrumente a chaque
  checkpoint (PR distincte) echantillonne en mode **evaluation** : ses
  vecteurs ne sont donc pas identiques a ceux-ci, et ils constituent la mesure
  plus propre. Les deux jeux ne se comparent pas vecteur par vecteur.
- **Echelle et bras** : ces artefacts sont ceux de l'echelle **2B** et de son
  contraste `N` vs `Np`. Le §6.3 du pre-enregistrement du panel exige, lui,
  les bras `N-signal` / `I-inoculation` / `N-informe` de `ict25_arms.py`
  (0,5 Go) — dont le bras **I**, retire de l'echelle 2B par #15061. Ces
  artefacts ne satisfont donc **pas** le §6.3 et ne rendent aucun verdict de
  panel. Le vehicule qui les satisfait est en cours (§3 ter) ; c'est lui qui
  portera les series par checkpoint.
- **Arbitrage tranche** : le choix du vehicule du panel — 0,5 Go faithful aux
  bras et a son preconditionnel (30 a 56 h de GPU), ou 2B avec reouverture du
  bras I (environ 5 h, bras analogues) — a ete **tranche par le coordinateur le
  2026-12-02** (decision c0221) : **0,5 Go**. Ce qui est decrit au §3 ter est
  le vehicule effectivement lance, ecrit avant la lecture des resultats.

## Voir aussi

- [`ict25-panel-persona-resultats.md`](ict25-panel-persona-resultats.md) — le
  pilote GPU du bras `N-signal` (graine 0) exécuté le 2026-12-14 sous la garde
  de charge : reproductibilité des métriques contre le rejeu commité, capacité
  de la garde mesurée, coût d'une paire (bras, graine), et ce que ce pilote ne
  dit pas
- [notebook-conventions.md](../../.claude/rules/notebook-conventions.md) ·
  [sota-not-workaround.md](../../.claude/rules/sota-not-workaround.md) ·
  [anti-regression.md](../../.claude/rules/anti-regression.md)
- `MyIA.AI.Notebooks/IIT/ICT-Series/scripts/ict25a_probe_battery.py` (le
  contrat) · `.../scripts/ict25a_scaleup_grpo.py` (le runner 2 Go) ·
  `.../scripts/ict25_arms.py` (le runner du vehicule 0,5 Go, PR #29894) ·
  `.../scripts/tests/test_ict25a_probe_battery.py` (21 tests, CPU, sans torch)
