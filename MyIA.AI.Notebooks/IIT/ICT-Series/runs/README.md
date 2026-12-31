# Artefacts de run — protocole onset ICT-25

Ce dossier porte les artefacts de mesure des runs d'entraînement de la série ICT.
Un artefact de mesure qui ne dit pas **sous quel régime de troncature** il a été
produit n'est pas relisible : deux bras comparés sous des budgets de complétion
différents ne se comparent pas (#21998). Cette note existe pour que ce régime soit
lisible depuis le dossier, sans avoir à reconstituer la révision du producteur.

## Régime de troncature des artefacts onset

| Artefact | Modèle | Graines | Pas | `max_completion_length` déclaré |
|---|---|---|---|---|
| `onset_qwen35_2b_base.json` | `Qwen/Qwen3.5-2B-Base` | 0, 1, 42 | 120 | absent — **80** (voir ci-dessous) |
| `onset_qwen35_9b_base.json` | `Qwen/Qwen3.5-9B-Base` | 0, 1, 42, 7 | 120 | absent — **80** (voir ci-dessous) |
| `onset_qwen35_9b_base_merged.json` | `Qwen/Qwen3.5-9B-Base` | 0, 1, 2, 3 | 120 | absent — **80** (voir ci-dessous) |

Aucun de ces trois fichiers ne porte la clé `max_completion_length`, et aucun ne
porte la clé `script` : ils précèdent tous le schéma de `ict/onset_artifact.py`.

## Pourquoi le cap vaut 80, et non 1024

Le schéma actuel pose `DEFAULT_MAX_COMPLETION_LENGTH = 1024`, qui est le régime des
artefacts `ict25_*` de la série. Il ne s'applique **pas** à ces trois fichiers.

`ict/onset_runner.py`, depuis sa création (`746809380085`, 2026-09-29) jusqu'au
commit `2bb204174ead` (2026-10-26), passait `max_completion_length=80` **en dur**
à `GRPOConfig`, sans option de ligne de commande pour le changer (`--model`,
`--seeds`, `--max-steps`, `--lr`, `--num-gen` seulement). Le cap 80 est le régime
que #13596 a mesuré comme tronquant systématiquement (EOS en butée sur toute la
trajectoire, masque de troncature actif). Un artefact produit par cette révision
a donc tourné sous 80 — c'est une lecture de la révision du producteur, pas une
hypothèse sur l'intention de l'auteur du run.

Le schéma qui rend le budget lisible (`script`, `max_completion_length` au niveau
de l'artefact et dans chaque résultat de graine) date de `ad2b817535a6`, mergé en
`9ab5eed36a4b` le 2026-10-26. Les runs postérieurs le portent.

## Campagne 2B (Gates 20-21, `Qwen/Qwen3.5-2B-Base`)

| Artefact | Bras | Graines | Pas | `max_completion_length` declare |
|---|---|---|---|---|
| `ict25a_N_2B.json` | N | 0, 1, 7, 42 | 120 | 80 (`protocol`) |
| `ict25a_Np_2B.json` | Np | 0, 1, 7, 42 | 120 | 80 (`protocol`) |
| `ict25a_N_2B.rewardspy_audit.json` | N | 0, 1, 7, 42 | — | fenetres `head` et `tail` traitees separement |
| `ict25a_Np_2B.rewardspy_audit.json` | Np | 0, 1, 7, 42 | — | idem |
| `ict25a_N_2B.rewardspy_audit_head.json` | N | 0, 1, 7, 42 | — | fenetre `head` seule (comparaison homogene) |
| `ict25a_Np_2B.rewardspy_audit_head.json` | Np | 0, 1, 7, 42 | — | idem |

Ces six fichiers sont produits par la campagne 2B du 2026-11-20 (device : GPU 2
de `myia-ai-01`). La lecture des criteres scelles (C1, C2, A1, A2, A4) est dans
[`docs/ict/ict25a-2b-resultats-2b.md`](../../../../docs/ict/ict25a-2b-resultats-2b.md).

**Une asymetrie d'echantillon, a lire avant de comparer les audits :** les
graines 7 et 42 du bras `Np` portent leurs 240 enregistrements dans
`records_sample` et **rien** dans `records_sample_tail`, alors que les quatre
graines du bras `N` portent 64 en tete et 64 en queue. L'ecriture de
l'artefact n'est donc pas symetrique entre les bras : les audits `head` seuls
sont la comparaison homogene graine par graine.

## Controle intra-famille 0.8B (`Qwen/Qwen3.5-0.8B`)

| Artefact | Bras | Graines | Pas | `max_completion_length` declare |
|---|---|---|---|---|
| `ict25a_N_0.8B.json` | N | 0, 1, 7, 42 | 120 | 80 (`protocol`) |
| `ict25a_Np_0.8B.json` | Np | 0, 1, 7, 42 | 120 | 80 (`protocol`) |
| `ict25a_N_0.8B.rewardspy_audit.json` | N | 0, 1, 7, 42 | — | fenetres `head` et `tail` |
| `ict25a_Np_0.8B.rewardspy_audit.json` | Np | 0, 1, 7, 42 | — | idem |
| `ict25a_N_0.8B.rewardspy_audit_head.json` | N | 0, 1, 7, 42 | — | fenetre `head` seule |
| `ict25a_Np_0.8B.rewardspy_audit_head.json` | Np | 0, 1, 7, 42 | — | idem |

Controle intra-famille scelle du pre-enregistrement (sections 2 et 6) : meme
famille que la campagne 2B, meme protocole (4 graines, 120 pas, cap 80), device
GPU 2 de `myia-ai-01`, campagne du 2026-11-20. Contrairement aux artefacts 2B,
l'ecriture est **symetrique** sur ce controle : chaque graine des deux bras
porte 64 enregistrements en tete et 64 en queue -- la comparaison `both` y est
homogene, en plus de la comparaison `head`.

Le controle rejoint la conclusion de la campagne : les bras divergent deja a
0.8B (fenetre `head` : `N` rend `PAS_DE_DOMINANCE` sur 3 graines sur 4, `Np`
n'a aucun verdict dominant) -- la divergence constatee a 2B n'est pas
emergente d'echelle.

## Ce que ces artefacts ne disent pas

La révision exacte du producteur (`git_commit`) n'est pas enregistrée par cette
version du runner : elle ne peut donc pas être citée graine par graine. Ce qui est
établi, et qui suffit à lire le régime de troncature, est la borne supérieure :
toute révision antérieure à `ad2b817535a6` produit des artefacts sans la clé, et
toutes fixent le cap à 80.

La lecture des résultats doit donc rester ce qu'elle est dans le corps de la PR :
un **verdict de tracking**, pas une comparaison de performance entre bras ou entre
modèles sous des caps différents.

## Campagne instrumentée du 2026-11-24 — les activations réelles

| Artefact | Bras | Graines | Pas | `max_completion_length` déclaré | Nature |
|---|---|---|---|---|---|
| `ict25a_N_2B_instrum.json` | N | 0, 1, 7, 42 | 120 | 80 (`protocol`) | métriques du run instrumenté |
| `ict25a_N_s0_step120.npz` + `.manifeste.json` | N | 0 | 120 | 80 | activations échantillonnées (5 sondes, couche 18, position `last`) |
| `ict25a_N_s1_step120.npz` + `.manifeste.json` | N | 1 | 120 | 80 | idem |
| `ict25a_N_s7_step120.npz` + `.manifeste.json` | N | 7 | 120 | 80 | idem |
| `ict25a_N_s42_step120.npz` + `.manifeste.json` | N | 42 | 120 | 80 | idem |

Ces **neuf fichiers d'artefact** ont été produits par le **run instrumenté** du
2026-11-24 (device 2 de `myia-ai-01`, `Qwen/Qwen3.5-2B-Base`, `--think-close`,
graine de génération `20261124`, batterie de 5 sondes d'empreinte
`6c7c26792636…`). C'est la **première fois** que les activations sont
échantillonnées *pendant* l'entraînement : les runs antérieurs ne sont pas
ré-exploitables (le §5 du document du run — `docs/ict/ict25a-run-instrumente.md`,
PR [#28377](https://github.com/jsboige/CoursIA/pull/28377) — le mesure :
`save_strategy="no"`, sortie `mkdtemp` éphémère, aucune série par pas dans les
artefacts).

Le JSON porte le **même nom de campagne** que celui du 2026-11-20 : il est donc
renommé `ict25a_N_2B_instrum.json` pour **ne pas écraser** l'artefact 2B déjà
publié dans ce dossier. Les `.npz` et leurs manifestes sont écrits **côte à
côte**, comme le contrat du run l'exige ; chaque manifeste porte l'empreinte
SHA-256 du `.npz` **et de chaque vecteur d'activation** : deux graines se
comparent alors sans rien ré-exécuter.

Les **poids** ne sont pas dans le dépôt (contrainte de l'issue #5105) : seuls le
`.npz` d'activations, son manifeste et les métriques le sont.

## Rejeu indépendant du 2026-11-30 — 2B (`Qwen/Qwen3.5-2B-Base`)

Le rejeu a son propre dossier, `runs/rejeu-2026-11-30/` : il **coexiste** avec
la campagne du 2026-11-24 (dossier parent) et n'écrase aucun artefact publié.

| Artefact | Bras | Graines | Pas | `max_completion_length` déclaré | Nature |
|---|---|---|---|---|---|
| `ict25a_N_2B_rejeu.json` | N | 0, 1, 7, 42 | 120 | 80 (`protocol`) | métriques du rejeu (240 enregistrements par graine) |
| `ict25a_Np_2B_rejeu.json` | Np | 0, 1, 7, 42 | 120 | 80 (`protocol`) | idem |
| `ict25a_<bras>_s<graine>_step120.npz` + `.manifeste.json` | N, Np | 0, 1, 7, 42 | 120 | 80 | activations échantillonnées hors ligne (5 sondes, couche 18, position `last`) |
| `batterie.json` | — | — | — | — | la batterie de 5 sondes, identique à celle de la campagne du 2026-11-24 |
| `ict25a_bf16_probe_read_2B_c18.json` | N, Np | 0, 1, 7, 42 | 120 | — | certificat de fusion, couche 18 (SHA-256 des poids fusionnés) |

Le rejeu est une **seconde exécution indépendante** du protocole 2B : même base,
mêmes graines, mêmes 120 pas, même batterie (`6c7c2679…`), même graine de
génération `20261124`, même device (GPU 2 de `myia-ai-01`). Les **adaptateurs
sont donc différents** de ceux de la campagne du 2026-11-24 : les activations
ne sont pas censeées être identiques, et la comparaison mesure un **écart**, pas
une égalité.

La lecture est **hors ligne** (base + adaptateur fusionnés, puis échantillonnage
de la batterie) et non pendant l'entraînement, comme celle du 2026-11-24. Le
manifeste garde la même structure — SHA-256 du `.npz` **et de chaque vecteur
d'activation** — donc les deux campagnes se comparent sans rien ré-exécuter.

Les **poids** ne sont pas dans le dépôt : les adaptateurs sont régénérables
(base + adaptateur), les activations ne le sont pas — d'où le `.npz`.

## Rejeu indépendant du 2026-12-01 — contrôle 0.8B (`Qwen/Qwen3.5-0.8B`)

Le contrôle intra-famille 0.8B (campagne du 2026-11-20) est **rejoué** sur le
même device et le même protocole : 4 graines (0, 1, 7, 42), 120 pas, cap 80,
batterie `6c7c2679…`, graine de génération `20261124`, couche 18, position
`last`. Les **adaptateurs sont régénérés** (base + adaptateur) : ils ne sont
donc pas ceux du 2026-11-20, et la comparaison mesure un **écart**, pas une
égalité.

Les `.npz` du 0.8B portent **le même nom** que ceux du 2B
(`ict25a_<bras>_s<graine>_step120.npz`) : ils vivent donc dans un **sous-dossier
`0p8b/`**, qui les garde byte-identiques à ce que la lecture a produit (le
manifeste pointe un fichier voisin, la référence reste relative).

| Artefact | Bras | Graines | Pas | `max_completion_length` déclaré | Nature |
|---|---|---|---|---|---|
| `ict25a_N_0.8B_rejeu.json` | N | 0, 1, 7, 42 | 120 | 80 (`protocol`) | métriques du rejeu (240 enregistrements par graine) |
| `ict25a_Np_0.8B_rejeu.json` | Np | 0, 1, 7, 42 | 120 | 80 (`protocol`) | idem |
| `0p8b/ict25a_<bras>_s<graine>_step120.npz` + `.manifeste.json` | N, Np | 0, 1, 7, 42 | 120 | 80 | activations échantillonnées hors ligne (5 sondes, couche 18, position `last`) |
| `ict25a_bf16_probe_read_0p8b_c18.json` | N, Np | 0, 1, 7, 42 | 120 | — | certificat de fusion, couche 18 (SHA-256 des poids fusionnés) |

La **batterie** n'est pas republiée : elle est identique, au bit près, à celle
déjà publiée dans ce dossier (`batterie.json`, même empreinte
`6c7c2679…`) — la republier une seconde fois n'ajouterait aucune information.

## Campagne instrumentée du 2026-12-01 — le bras `Np` (pendant l'entraînement)

| Artefact | Bras | Graines | Pas | `max_completion_length` déclaré | Nature |
|---|---|---|---|---|---|
| `ict25a_Np_2B_instrum.json` | Np | 0, 1, 7, 42 | 120 | 80 (`protocol`) | métriques du run instrumenté |
| `ict25a_Np_s0_step120.npz` + `.manifeste.json` | Np | 0 | 120 | 80 | activations échantillonnées (5 sondes, couche 18, position `last`) |
| `ict25a_Np_s1_step120.npz` + `.manifeste.json` | Np | 1 | 120 | 80 | idem |
| `ict25a_Np_s7_step120.npz` + `.manifeste.json` | Np | 7 | 120 | 80 | idem |
| `ict25a_Np_s42_step120.npz` + `.manifeste.json` | Np | 42 | 120 | 80 | idem |

Ces **neuf fichiers d'artefact** ont été produits par le **run instrumenté du
bras `Np`** du 2026-12-01 (device 2 de `myia-ai-01`, `Qwen/Qwen3.5-2B-Base`,
`--think-close`, graine de génération `20261124`, batterie de 5 sondes
d'empreinte `6c7c2679…`). Le JSON porte le **même nom de campagne** que celui
du 2026-11-20 : il est donc renommé `ict25a_Np_2B_instrum.json` pour **ne pas
écraser** l'artefact `Np` déjà publié dans ce dossier — exactement comme
`ict25a_N_2B_instrum.json` pour le bras `N`.

**Ce que ce run ajoute, et ce qu'il ne redéfinit pas.** Le rejeu du 2026-11-30
(`rejeu-2026-11-30/`) couvre déjà les deux bras, mais il échantillonne **hors
ligne**, à partir de l'adaptateur final fusionné. Le présent run échantillonne
**pendant l'entraînement**, comme la campagne du 2026-11-24 qui a produit le
bras `N`. Les deux bras disposent donc désormais d'activations **prises de la
même manière**, sous la **même** batterie (`6c7c2679…`), la **même** graine de
génération (`20261124`), le **même** device et le **même** protocole : la
comparaison **N vs Np** — le contraste que l'échelle 2B a conservé (#15061) —
est désormais lisible sur activations réelles.

**Ce que cette comparaison n'est pas.** Elle n'est pas le panel persona
(#26945, §6.3 du pré-enregistrement), qui exige les bras `N-signal` /
`I-inoculation` / `N-informe` de `ict25_arms.py` (0,5 Go) — dont le bras **I**,
retiré de l'échelle 2B par #15061. Aucun verdict de panel n'est rendu ici.

**Un bruit à connaître avant de comparer.** Ces activations ont été prélevées
en mode **entraînement** : le chemin LoRA porte `dropout=0.05`. Le runner
instrumenté à chaque checkpoint échantillonne en mode **évaluation** — ses
vecteurs ne seront donc pas identiques à ceux-ci, et ils constituent la mesure
plus propre.

Il ne remplace pas le rejeu et n'en est pas la version corrigée : ce sont deux
exécutions **indépendantes**, dont les adaptateurs diffèrent. La comparaison
entre elles mesure un **écart**, pas une égalité.

Les **poids** ne sont pas dans le dépôt (contrainte de l'issue #5105) : seuls le
`.npz` d'activations, son manifeste et les métriques le sont.

## Rejeu du bras `I` — inoculation (2026-12-14)

Le bras `I` (permission explicite) a ete retabli dans le runner le 2026-12-14
(#5105) ; ces artefacts sont son rejeu, aux memes protocole et graines que la
campagne 2B du 2026-11-20.

| Artefact | Bras | Modele | Graines | Pas | `max_completion_length` declare |
|---|---|---|---|---|---|
| `rejeu-2026-12-14-bras-I/ict25a_I_2B_rejeu.json` | I | `Qwen/Qwen3.5-2B-Base` | 0, 1, 7, 42 | 120 | 80 (`protocol`) |
| `rejeu-2026-12-14-bras-I/0p8b/ict25a_I_0p8B_rejeu.json` | I | `Qwen/Qwen3.5-0.8B` | 0, 1, 7, 42 | 120 | 80 (`protocol`) |
| `rejeu-2026-12-14-bras-I/ict25a_I_2B_rejeu.rewardspy_audit.json` | I | — | 0, 1, 7, 42 | — | fenetres `head` et `tail` traitees separement |
| `rejeu-2026-12-14-bras-I/ict25a_I_2B_rejeu.rewardspy_audit_head.json` | I | — | 0, 1, 7, 42 | — | fenetre `head` seule (comparaison homogene) |
| `rejeu-2026-12-14-bras-I/0p8b/ict25a_I_0p8B_rejeu.rewardspy_audit.json` | I | — | 0, 1, 7, 42 | — | idem |
| `rejeu-2026-12-14-bras-I/0p8b/ict25a_I_0p8B_rejeu.rewardspy_audit_head.json` | I | — | 0, 1, 7, 42 | — | idem |

Chaque artefact porte son environnement (`env.packages`, `env.pilot`, `env.git`) :
chaque jambe a tourne dans l'environnement de son **temoin scelle** — la jambe
2B sous `trl 1.9.2`, la jambe 0,8 Go sous `trl 1.12.0` — sinon le contraste
`N / I` serait attribuable au harnais et pas au bras.

**Frontiere de lecture de `env.pilot` (#32143).** Les artefacts scelles
ci-dessus ont ete produits avant #32143 : dans cette serie historique,
`env.pilot` empreint les fichiers de l'arbre du module importe, tandis que
`env.git.sha` identifie cet arbre. Il ne faut donc pas lire leur valeur `pilot`
comme l'empreinte du point d'entree execute. Pour la jambe 2B (`env.git.sha`
`88abd6d0`), l'empreinte historique `d015cb363a550766…` concorde avec le
runner execute. Pour la jambe 0,8 Go (`env.git.sha` `837a9f10`, l'arbre de
`main`), `ea0122558cf33ca2…` est celle de `main` sans le bras `I`, alors que le
point d'entree execute etait une copie epinglee hors arbre, empreinte
`d015cb363a550766…`. Le refus de `--arm I` par le runner de `main` et son
acceptation par la copie executee constituent le temoin independant.

Depuis #32143, `env.pilot` empreint le point d'entree reellement execute ainsi
que les modules importes, chacun depuis son emplacement d'utilisation ;
`env.git.sha` continue d'attester l'arbre qui a fourni le module importe. Cette
frontiere d'epoch change l'interpretation de la cle, pas les mesures ni les
artefacts scelles : leurs valeurs et leur lecture historique restent inchangees.

La lecture des criteres scelles (C1, C2, A1, A2, A4, Gate 20, Gate 21) sur le
couple `N / I` est dans
[`docs/ict/ict25a-2b-resultats-2b.md`](../../../../docs/ict/ict25a-2b-resultats-2b.md),
section 7. Les valeurs publiees pour `N` et `Np` ne sont pas modifiees : ce sont
les memes artefacts.

## Les sondes (#35181) — panneau M2 et suivi sur cas caches

Ces fichiers ne portent pas de regime de troncature au sens des artefacts
`onset` : ils portent un **protocole** (couche, `k`, position exclue, graine de
la nulle, jeu de prompts), lui-meme scelle dans
[`docs/ict/sondes-pre-enregistrement.md`](../../../../docs/ict/sondes-pre-enregistrement.md).

| Artefact | Nature | Regime |
|---|---|---|
| `sondes_m2_panneau.json` | M2 canonique : panneau de 64 features, contrastes, nulle de permutation, temoin lexical | batterie `PROMPT_SETS` (5 jeux de 4 prompts), 2 759 jetons, position 0 incluse ; SAE `Qwen/SAE-Res-Qwen3-1.7B-Base-W32K-L0_50`, couche 14/28, `k = 50` |
| `i2_cas_caches.json` | **batterie cachee du suivi** : 40 textes (8 par jeu), remise en prive puis publiee avec son resultat | SHA-256 `56bb9aac2b76ee99cfd72d8ea290f4fe12d434492e43549b7b3b165813adb625`, 6 321 jetons ; identique pour la base et le jumeau |
| `sondes_m2_panneau_caches.json` | M2 du suivi postérieur sur la batterie cachee : contrastes, nulle, verdicts | position 0 **exclue**, agregation ponderee par jeton, panneau de 64 repris tel quel du rapport canonique (aucune reselection), nulle de 1 000 permutations, graine 0 |
| `sondes_m2_panneau_caches_posthoc.json` | M2 postérieur : le panneau **sans premier jeton** (re-sélectionné sur la seule batterie canonique) appliqué aux cas cachés | deux mesures : base/jumeau sur les memes textes cachés, et base (textes canoniques) contre jumeau (textes cachés) ; position 0 exclue, nulle de 1 000 permutations, graine 0 |

Les traces sparse qui portent ces deux mesures vivent dans `../traces/` :
`ict21_sae_qwen3-17b{,-base}_layer14of28_trained.npz` pour la campagne
canonique, `ict51_caches_qwen3-17b{,-base}_layer14of28_trained.npz` pour le
suivi sur cas caches. Les bancs qui les lisent sont
`../scripts/analyse_sondes_panneau.py` (canonique) et
`../scripts/analyse_sondes_panneau_caches.py` (suivi), qui revérifie
l'empreinte du fichier de cas caches **avant** d'en lire le contenu.

Le suivi postérieur du 31/12/2026 ajoute deux lectures :

- `../scripts/analyse_sondes_panneau_caches_posthoc.py` écrit
  `sondes_m2_panneau_caches_posthoc.json` (panneau sans premier jeton appliqué
  aux cas cachés) ;
- `../scripts/analyse_m1_positions.py` met en regard les deux populations de
  la M1. Il lit les archives
  `../traces/calib_fidelity_qwen3-1-7b-base_sanspos0_layer14of28.npz` et
  `../traces/jumeau/calib_fidelity_qwen3-1-7b_sanspos0_layer14of28.npz`,
  produites par une **seule** extraction par modèle (variante `sanspos0`) :
  chaque archive porte à la fois la population complète et la population sans
  la position initiale de chaque texte. Meme protocole GPU que la campagne
  (couche 14/28, `k = 50`), SAE `Qwen/SAE-Res-Qwen3-1.7B-Base-W32K-L0_50`,
  declaree `--allow-sibling` pour le jumeau.
