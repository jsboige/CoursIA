# Pré-enregistrement — LSD et complexité temporelle sur PharmacoMEG : la hausse de HFD et de LZC survit-elle à la puissance oscillatoire et au fond apériodique ?

> **Grade C explicite.** Ce document **scelle** le protocole d'une analyse de **données réelles** : le sous-ensemble LSD du jeu public PharmacoMEG 1/f (doi:[10.7910/DVN/9Q1SKM](https://doi.org/10.7910/DVN/9Q1SKM), CC0). Il est commité **avant toute statistique calculée sur ces données**. Il suit le précédent des cases Kastrup ([`kastrup-dissociation-pre-enregistrement.md`](kastrup-dissociation-pre-enregistrement.md)) et Hoel ([`hoel-causal-emergence-pre-enregistrement.md`](hoel-causal-emergence-pre-enregistrement.md)) : source primaire lue et archivée, protocole commité avant l'instrument et la mesure, verdicts bornés. Le carnet d'exécution vient dans un commit fils, et la parenté des commits porte l'antériorité.
>
> **Cycle du 2026-12-01**, lane `myia-po-2024:CoursIA`. Claim : `[CLAIMED]` sur [#20463](https://github.com/jsboige/CoursIA/issues/20463) (commentaire 7315118887), borné à ce fichier et à `docs/ict/README.md`. Epic parente : [#20298](https://github.com/jsboige/CoursIA/issues/20298). Arbitrage du coordinateur, Q3 (i) sur #20298 (commentaire 7313542508) : le pré-enregistrement est fusionné avant l'email aux auteurs du papier, et l'email le cite par ce chemin.

## 1. Source primaire, données et archivage

**Source** : Venkatesh Subramani, Timothy Nest, et al., « LSD reconfigures cortical dynamics through faster brain rhythms and increased fractal dimension », *Communications Biology* 9:1244 (2026), DOI [10.1038/s42003-026-10629-7](https://doi.org/10.1038/s42003-026-10629-7), CC-BY, accès ouvert.

**Archivage au gisement** ([bibliography-hygiene](../../.claude/rules/bibliography-hygiene.md)) : `G:\Mon Drive\MyIA\IA\Bibliographie IA\Consciousness\2026 - Subramani, Nest, et al - LSD Reconfigures Cortical Dynamics Through Faster Brain Rhythms and Increased Fractal Dimension (Communications Biology 9-1244, DOI 10.1038_s42003-026-10629-7, CC-BY, OA).pdf`.

**Méthode de lecture** : texte intégral extrait (16 pages), lu sur les Méthodes (p. 2-5) et les Résultats (p. 5-8). Chaque citation ci-dessous a été relue dans le passage source extrait.

**Données** : *PharmacoMEG 1/f data*, Harvard Dataverse, licence CC0 1.0, 136 enregistrements FieldTrip `.mat`, inventaire lu par l'API Dataverse. La notice rattache le dépôt à Muthukumaraswamy & Liley (2018, *NeuroImage*). Cette publication n'est ni archivée ni lue, et rien ne lui est attribué ici. Le sous-ensemble LSD compte **15 paires** `LSD_LSD_<id>.mat` / `LSD_PLA_<id>.mat`, soit 30 enregistrements et 15,3 Go. Identifiants : `010514_1`, `010813_4`, `040914_1`, `040914_2`, `041213_1`, `070814_2`, `090714_2`, `140514_1`, `140514_2`, `200814_1`, `230911_1`, `240107_6`, `270613_1`, `290514_2`, `310714_1`.

**Correspondance avec les enregistrements du papier (SUPPOSÉE, non établie).** Le papier analyse « MEG data from 17 participants collected by Carhart-Harris and colleagues », enregistrées avec « a CTF-275 system at 1200 Hz (0–300 Hz bandpass), with four excessively noisy sensors turned off », chaque enregistrement durant 7 minutes (p. 2). Le seul fichier dont la structure a été lue porte 271 canaux, 504 000 échantillons et 1200 Hz (§4bis). Or 275 − 4 = 271, et 504 000 / 1200 = 420 s = 7 min. La concordance est donc forte, mais elle reste une inférence : la notice ne nomme ni les participants, ni la condition (repos yeux fermés ? écoute musicale ?).

## 2. Le cadre en deux phrases

Le papier pose **trois** hypothèses, pas quatre : « (H1) LSD induces region-specific shifts in oscillatory peak frequencies; (H2) LSD induces genuine attenuation of oscillatory power independent of peak-frequency shifts; (H3) music potentiates LSD-induced neural effects by amplifying changes in oscillatory organization and temporal complexity » (p. 2). La hausse de complexité est un **résultat** et non une hypothèse : « Both LZC and HFD increased across the cortex under LSD (Fig. 3A, final two rows), with maximal effects again observed in posterior regions (p < 10⁻⁵) » (p. 8).

Ce résultat est rapporté **à côté** de l'aplatissement apériodique et de l'atténuation de la puissance oscillatoire, pas **conditionnellement** à eux. Les mots « partial » et « covariate » n'apparaissent pas dans le PDF. La lecture par domaines fonctionnels (Fig. 4, panneaux G-H, p. 8) rapproche les deux familles sans les séparer : « Across domains, systems showing the strongest aperiodic reconfiguration also exhibited the largest increases in temporal complexity. » Le décodage multi-domaine (Fig. 3C, p. 8) range les mesures de complexité, les paramètres apériodiques et la puissance spectrale parmi les contributions les plus fortes. Le texte ne donne pas de précision multi-domaine chiffrée.

## 3. La question falsifiable

Les carnets synthétiques de la série transposent les instruments du papier sur des signaux contrôlés : HFD et LZC (ICT-36c, ICT-36d), plancher de bruit (ICT-36e), paramétrisation spectrale (ICT-36f), interaction drogue × musique (ICT-36g), forêt aléatoire en validation croisée imbriquée (ICT-36h) — index : [README de la série](../../MyIA.AI.Notebooks/IIT/ICT-Series/README.md). Ils montrent que HFD et LZC montent **par deux voies distinctes** : quand les corrélations temporelles diminuent (aplatissement du fond apériodique, ICT-36d), et quand la puissance oscillatoire baisse sur un fond inchangé, plancher de bruit des capteurs compris (ICT-36e). Sous LSD, les deux se produisent ensemble.

**Question** : sur les paires LSD/placebo de PharmacoMEG, au niveau capteur, la hausse de HFD induite par le LSD :

- (i) **disparaît-elle** quand on contrôle la puissance oscillatoire et le décalage (offset) apériodique ? C'est la voie de la puissance ;
- (ii) **correspond-elle quantitativement** à ce que l'aplatissement apériodique mesuré prédit par le pont HFD ↔ exposant calibré ? C'est la voie apériodique ;
- (iii) **dépasse-t-elle** les deux ? C'est une dynamique propre que les deux voies n'expliquent pas.

Quatre questions de réplication accompagnent la question principale : le signe et la topographie de la hausse (P0), le déplacement des pics par sujet (P3), la forme de la réponse de LZC (P4) et la hiérarchie des familles de traits au décodage (P5).

**Anti-duplication** : ICT-36c à ICT-36h travaillent sur des signaux synthétiques uniquement. Le chargeur `ict/meg_fieldtrip.py` (PR [#26118](https://github.com/jsboige/CoursIA/pull/26118)) lit des fenêtres bornées (16 capteurs, 10 s au plus) et n'a produit aucun contraste. Aucun fichier du dépôt ne contient de statistique calculée sur PharmacoMEG (vérifié par recherche dans l'arbre au 2026-12-01).

## 4. Prédiction chiffrée scellée

### Substrat

- **Données d'analyse** : les 15 paires LSD, niveau capteur, 271 gradiomètres axiaux, enregistrement entier (environ 420 s).
- **Données de calibration, disjointes** : `TGB_PLA` (15 enregistrements placebo d'une autre étude du dépôt), moins `240107_6`, seul identifiant commun avec le sous-ensemble LSD, soit **14 enregistrements**. Leur taille (366-368 Mo contre 509-515 Mo) suggère des enregistrements plus courts : SUPPOSÉ, à vérifier par G0.
- **Lecture** : `ict/meg_fieldtrip.py` est étendu dans le commit fils par une fonction de lecture d'enregistrement entier qui garde les mêmes contrôles (étiquettes jointes par nom, `meggrad` en T, fréquence d'échantillonnage, axe de temps), avec tests. Les fichiers sont stockés hors dépôt et ne sont jamais commités.

### Prétraitement (gelé)

Il reprend celui du papier (p. 3-4), à deux écarts déclarés près.

1. Filtre passe-bande 1-120 Hz puis coupe-bande à 50 et 100 Hz, avec `mne.filter.filter_data` et `mne.filter.notch_filter` (paramètres par défaut, phase nulle), comme le papier (« bandpass filtered between 1 and 120 Hz », « notch-filtered at 50 and 100 Hz »).
2. Époques de 2 s sans recouvrement (210 par enregistrement de 7 min, comme le papier).
3. **Autoreject** (`autoreject.AutoReject`, paramètres par défaut, graine 0) : les époques rejetées sont exclues, les époques réparées sont gardées. **Écart 1** : le papier fait deux passes d'Autoreject encadrant une ICA (Picard). Ici, il n'y a **pas d'ICA**, car aucun canal EOG ou ECG n'est identifié dans `data.label`, ce qui interdit un étiquetage objectif des composantes. Une seule passe d'Autoreject est faite.
4. **Spectre** : Welch par époque (fenêtre de Hann de 2 s, résolution de 0,5 Hz), moyenné sur les époques retenues. Interpolation linéaire à 50 et 100 Hz sur une largeur de 3 Hz, avant paramétrisation, comme le papier.
5. **Paramétrisation spectrale** (specparam/FOOOF, version consignée à l'exécution) : mode apériodique fixe, plage 1-120 Hz, `max_n_peaks = 5` (papier). Choix propres, non précisés par le papier : `peak_width_limits = (1, 12)` (au moins deux fois la résolution), `min_peak_height = 0`, `peak_threshold = 2`. Deux bras de robustesse sont rapportés sans décider : la plage 1-45 Hz (papier, Supplementary Fig. S2) et le mode `knee`.
6. **Traits spectraux**, avec des bandes fixées a priori par ce scellé (le papier ne les chiffre pas) : alpha `[6, 15)` Hz, bêta `[15, 35)` Hz, assez larges pour contenir un déplacement de +2 Hz (alpha) et de +5 Hz (bêta).
   - **CF** : fréquence centrale du pic gaussien le plus haut dans la bande, absente si aucun pic n'y tombe.
   - **PP** (Peak Power) : maximum, dans la bande, du spectre aplati `log10 PSD − ajustement apériodique`. C'est la définition du papier (« maximum pure oscillatory activity in the specified band », p. 4).
   - **χ** (exposant) et **b** (offset) : paramètres apériodiques.
7. **HFD** : `antropy.higuchi_fd(x, kmax=18)` par époque et par capteur, puis moyenne sur les époques retenues, comme le papier (Kmax = 18 choisi par détection de coude sur [2, 50], p. 4).
8. **LZC** : par capteur, sur la concaténation des époques retenues, binarisée au seuil de la moyenne, avec `antropy.lziv_complexity(..., normalize=True)`. La normalisation `log₂(n)/n` d'antropy diffère de `log(n)/n` du papier (p. 4) d'un facteur constant, ce qui ne change ni signe ni rang.
9. **Groupes de capteurs** (étiquettes CTF `M[LRZ][CFOPT]nn`) : **postérieur** = O et P ; **antérieur** = F ; **global** = les 271 capteurs.
10. **Statistique** : avec n = 15 paires, le test de permutation par inversion de signe est **exact** (2¹⁵ = 32 768 configurations énumérées). Les cartes sur les 271 capteurs sont corrigées par t-max. **Écart 2** : le papier travaille sur 360 régions sources (dSPM, parcellisation de Glasser) avec 50 000 permutations (p. 5). Sans IRM individuelle, aucune source n'est reconstruite ici.

### Calibration (gelée sur données disjointes AVANT toute statistique LSD)

- **Pont synthétique g(χ)** : bruit gaussien en loi de puissance `1/f^χ`, χ de 0,5 à 3,0 par pas de 0,05, 20 réalisations par valeur, généré à 1200 Hz sur 420 s et passé par **le même** pipeline (filtres, époques, HFD Kmax = 18). g(χ) est la médiane de HFD, interpolée de façon monotone. La relation théorique `HFD ≈ (5 − β)/2` (signaux de type mouvement brownien fractionnaire, 1 < β < 3) ne sert pas telle quelle : à 1200 Hz avec Kmax = 18, HFD est surtout sensible aux échelles d'environ 33 à 120 Hz et au filtrage, d'où une courbe empirique.
- **Faisabilité sur `TGB_PLA` moins `240107_6`** : pipeline complet de bout en bout, R² médian de l'ajustement specparam global, détection d'un pic alpha, taux d'époques retenues, temps de calcul.
- La courbe g(χ) et le rapport de faisabilité sont **commités avant** le premier commit qui contient une statistique LSD.

### Portes

| Porte | Contenu | Échec |
|---|---|---|
| **G0** — structure | Les 30 enregistrements LSD et les 14 enregistrements de calibration se téléchargent, avec un MD5 conforme à Dataverse. Chacun se charge : `data.trial` en 271 × N, `fsample = 1200`, étiquettes CTF, ensembles d'étiquettes identiques au sein d'une paire. Pour les fichiers LSD, la lecture se limite aux formes, à la fréquence et aux étiquettes. | `NON CONCLUSIF_INSTRUMENT`. Si `TGB_PLA` n'est pas à 1200 Hz, la calibration passe sur `KET_PLA` moins `041213_1` et `240107_6` (16 enregistrements), par amendement pré-exécution. |
| **G1** — faisabilité | Sur la calibration : R² médian ≥ 0,90 ; pic alpha détecté dans ≥ 12/14 enregistrements ; ≥ 70 % des époques retenues en médiane. | Les **réglages du pipeline** (pas les bandes des prédictions) peuvent être amendés **avant** toute lecture LSD. Si le temps projeté de LZC concaténé sur 30 enregistrements dépasse 6 h, LZC passe à la moyenne par époque, par amendement pré-exécution. |
| **G2** — objet | **P0a tenue** : la hausse globale de HFD existe. | P1, P2 et P6 sont **sans objet** ; verdict global `SANS OBJET` (§ Verdicts). |
| **G3** — témoin positif | **P3-alpha** n'est pas `NON RÉPLIQUÉ` : le déplacement du pic alpha vers le haut (environ +2 Hz, Fig. 3A ; texte p. 8, décodage > 82 %) sert de témoin positif. | Verdict global `NON CONCLUSIF_SUBSTRAT` : la correspondance du substrat avec les enregistrements ou la condition du papier est mise en doute. L'échec de P3 est rapporté comme un résultat. |

### Observables par sujet (s = 1..15)

- `ΔHFD_s`, `ΔLZC_s` : différence LSD − placebo, en moyenne sur un groupe de capteurs.
- `χ`, `b`, `CF`, `PP` : par enregistrement, sur le spectre moyenné du groupe de capteurs ; par capteur pour les cartes (P4, P6).
- **Niveau époque** (P1) : pour chaque époque retenue, HFD moyen du groupe postérieur, et paramètres `PPα_e`, `b_e` tirés de la paramétrisation du spectre de l'époque moyenné sur ce groupe (mêmes réglages).

### Prédictions (scellées : aucune bande ne sera recalibrée après mesure)

| # | Prédiction | Bande / critère |
|---|---|---|
| **P0a** (réplication du signe) | La HFD globale monte sous LSD : `ΔHFD_s` sur les 271 capteurs | médiane > 0 **ET** inversion de signe unilatérale p < 0,05. LZC est rapportée en parallèle, sans décider. |
| **P0b** (réplication de la topographie) | Le maximum est postérieur : `ΔHFD_post,s − ΔHFD_ant,s` | médiane > 0 **ET** p < 0,05 (unilatéral) → `RÉPLIQUÉ` ; sinon `NON RÉPLIQUÉ` |
| **P1** (voie de la puissance) | Par sujet, régression au niveau époque (sessions LSD et placebo réunies, environ 400 époques) : `HFD_e = a + d·drogue_e + c₁·PPα_e + c₂·b_e + ε`. On obtient `d_s|cov`, à comparer à `d_s` (même régression sans covariables). `S = médiane(d_s|cov) / médiane(d_s)`. | `SURVIT` : S ≥ 0,5 **ET** inversion de signe sur `d_s|cov` p < 0,05. `DISPARAÎT` : S ≤ 0,25. Sinon `INDÉTERMINÉ`. Si médiane(`d_s`) ≤ 0 : `NON CONCLUSIF`. |
| **P1, garde de colinéarité** | Si le VIF de `drogue` dépasse 10 chez plus de 5 sujets, le bras de régression ne décide pas : le **bras d'appariement** tranche. Au sein de chaque sujet, les époques LSD et placebo sont appariées sur (`PPα_e`, `b_e`), avec un caliper de 0,2 écart-type par covariable. `S` est recalculé sur la différence appariée. | Il faut ≥ 30 paires appariées chez ≥ 12/15 sujets, sinon `NON CONCLUSIF`. Bras secondaire rapporté sans décider : covariables + `PPβ_e`, et LZC comme variable expliquée. |
| **P2** (voie apériodique) | `ΔHFD_ap,s = g(χ_LSD,s) − g(χ_PLA,s)` sur le groupe postérieur. `R = médiane(ΔHFD_obs,s) / médiane(ΔHFD_ap,s)`. | `COHÉRENT` : R ∈ [0,67 ; 1,5]. `EXCÈS` : R > 1,5. `DÉFICIT` : R < 0,67. |
| **P2, gardes** | (a) Aplatissement mesuré : `Δχ_s < 0` en médiane, inversion de signe unilatérale p < 0,05, et médiane(`ΔHFD_ap,s`) > 0. (b) Le pont décrit le niveau de base : `\|médiane(HFD_PLA,s − g(χ_PLA,s))\| ≤ 0,20`. | (a) échoue : `NON CONCLUSIF`. (b) échoue : `NON CONCLUSIF_PONT` (le pont ne décrit pas les données réelles, plancher de bruit compris). |
| **P3** (déplacement des pics, par sujet) | Spectre global : `Δf_s = CF_LSD,s − CF_PLA,s`, par bande. `n_eval` = sujets ayant un pic dans la bande aux deux sessions. | Si n_eval < 12 : `NON CONCLUSIF`. `RÉPLIQUÉ` : `Δf_s > 0` chez ≥ ⌈0,8·n_eval⌉ sujets (binomiale unilatérale p ≤ 0,019 pour n_eval de 12 à 15 ; p = 0,0176 à 15) **ET** médiane dans la bande — alpha [1 ; 3] Hz, bêta [2,5 ; 7,5] Hz. `RÉPLIQUÉ EN SIGNE, HORS BANDE` : le décompte tient, mais la médiane sort de la bande (le sens est rapporté). `NON RÉPLIQUÉ` : le décompte échoue. |
| **P4** (forme de la réponse de LZC) | Par sujet, sur les 271 capteurs : `ΔLZC_i = a + b·(−Δχ_i) + c·(−Δχ_i)²`. Inversion de signe sur les 15 coefficients. | `DÔME` : médiane(c) < 0, p < 0,05, **ET** sommet `−b/2c` dans l'intervalle interdécile de `−Δχ_i` (tous sujets réunis). `MONOTONE` : c non significativement négatif **ET** médiane(b) > 0, p < 0,05. Sinon `INDÉCIS`. |
| **P5** (décodage) | 30 échantillons (15 sujets × 2 sessions), traits = valeurs par capteur d'une famille. Forêt aléatoire, validation croisée imbriquée `StratifiedGroupKFold` (groupes = sujets, externe K = 4, interne K = 3), comme le papier (p. 5). Grille : `n_estimators` ∈ {200, 500}, `max_depth` ∈ {None, 5}, `max_features` ∈ {"sqrt", 0,3}. 20 répétitions (graines 0-19), et 1000 permutations des étiquettes **au sein de chaque sujet**. Un CF absent est imputé par la médiane de l'enregistrement sur les capteurs, et le taux d'absence est rapporté. | **P5a** : CFα et CFβ ≥ 0,70, LZC et HFD ≥ 0,65, chacun avec p < 0,05 → `TENUE` (4/4), `PARTIELLE` (2-3), `NON TENUE` (≤ 1). Ces bandes sont plus basses que celles du papier (> 82 % pour la fréquence des pics, > 76 % pour la complexité, p. 8) : niveau capteur et n = 15. **P5b** : écart = moyenne(CFα, CFβ) − moyenne(LZC, HFD) ; `CONFORME` si ≥ 0 (l'ordre du papier), `INVERSÉ` si ≤ −0,10, sinon `INDÉCIS`. **P5c** : apport = précision(spectral + complexité) − précision(spectral), où spectral = CFα, CFβ, PPα, PPβ, χ, b ; `REDONDANTE` si ≤ 0,03, `APPORT PROPRE` si ≥ 0,07, sinon `INDÉCIS` ; si précision(spectral) ≥ 0,95, `NON CONCLUSIF` (plafond). |
| **P6** (coïncidence des cartes) | Cartes t de groupe sur les 271 capteurs (LSD − placebo, appariées). Carte de perte de puissance `P = −(t_PPα + t_PPβ)/2` ; carte apériodique `A = −t_χ`. `Δρ = Spearman(t_HFD, P) − Spearman(t_HFD, A)`, avec un intervalle à 95 % par bootstrap sur les sujets (2000 tirages, centiles). | `PUISSANCE` : Δρ > 0, intervalle excluant 0. `APÉRIODIQUE` : Δρ < 0, intervalle excluant 0 ; c'est la lecture par domaines du papier (Fig. 4). Sinon `INDÉCIS`. Même calcul pour LZC, en secondaire : s'il décide dans le sens **opposé** à HFD → `MIXTE`. |

**Analyse de sensibilité, sans décision** : P0, P1, P2 et P3 sont recalculées sans la paire `010514_1`, seule paire exposée avant le scellé (§4bis).

### Verdicts bornés sur la question du §3

Ordre d'évaluation : G0 et G1, puis G2, puis G3, puis les quatre branches.

- `NON CONCLUSIF_INSTRUMENT` : G0 ou G1 échoue et aucun amendement pré-exécution ne le répare.
- `SANS OBJET` : G2 échoue, il n'y a pas de hausse de HFD à expliquer. P0a non tenue est elle-même le résultat principal (non-réplication).
- `NON CONCLUSIF_SUBSTRAT` : G3 échoue.
- **`EXPLIQUÉE PAR LA PUISSANCE`** : P1 `DISPARAÎT` ∧ P6 `PUISSANCE`. La hausse de complexité est portée par la baisse de puissance oscillatoire face au plancher de bruit : c'est le confondant.
- **`EXPLIQUÉE PAR L'APÉRIODIQUE`** : P1 `SURVIT` ∧ P2 `COHÉRENT` ∧ P6 `APÉRIODIQUE`. La hausse suit quantitativement l'aplatissement, ce qui est la lecture la plus proche de la phrase par domaines du papier.
- **`DYNAMIQUE PROPRE`** : P1 `SURVIT` ∧ P2 `EXCÈS`. La hausse dépasse ce que la puissance et l'aplatissement expliquent.
- `NON CONCLUSIF` : toute autre combinaison, y compris P2 `NON CONCLUSIF_PONT` hors de la première branche.

P0b, P3, P4 et P5 ont leurs verdicts propres, rapportés tels quels. Ils ne modifient pas le verdict sur le §3, sauf P3-alpha par G3.

## 4bis. Exposition préalable aux données (déclaration)

Avant ce scellé, deux PR ont ouvert des fichiers du sous-ensemble LSD. **Les 28 autres fichiers n'ont jamais été ouverts.**

1. **PR [#26086](https://github.com/jsboige/CoursIA/pull/26086)** (mergée le 2026-11-14) : `loadmat` de `LSD_LSD_010514_1.mat` (datafile 3178403). Seules la forme 271 × 504 000 et `fsample = 1200` sont rapportées.
2. **PR [#26118](https://github.com/jsboige/CoursIA/pull/26118)** (mergée le 2026-11-12, hors flotte) : `LSD_LSD_010514_1.mat` (3178403) et `LSD_PLA_010514_1.mat` (3178424) sont chargés, avec vérification du MD5. La structure FieldTrip est établie : `data.trial`, `data.label` (271 noms), `data.hdr.label` (339 noms, ordre différent), `hdr.chantype` `meggrad`, `hdr.chanunit` T, `data.time`. **Deux canaux sur une fenêtre de 2 s** ont été passés à antropy 0.2.3 (`higuchi_fd`, `lziv_complexity`), et la lecture a été recoupée avec `mne.io.read_raw_fieldtrip` 1.10.2. **Aucune valeur et aucun contraste n'ont été rapportés**, ni dans la PR ni dans le dépôt.

Conséquence : l'auteur de ce scellé n'a vu aucune valeur de HFD, de LZC ou de spectre sur ces données. La paire `010514_1` reste dans l'analyse, car l'exclure biaiserait l'échantillon, et l'analyse de sensibilité sans elle est rapportée.

## 5. Greffe sur la série (lecture, jamais un claim)

Les carnets ICT-36c à ICT-36h montrent ce que chaque instrument peut et ne peut pas détecter sur des signaux contrôlés. Ce scellé est la première marche où ces instruments rencontrent des données réelles. Un verdict `EXPLIQUÉE PAR LA PUISSANCE` donnerait raison au piège mesuré dans ICT-36e. Un verdict `EXPLIQUÉE PAR L'APÉRIODIQUE` donnerait au pont d'ICT-36c sa première vérification empirique. Ni l'un ni l'autre ne dirait quoi que ce soit de l'expérience vécue sous LSD.

## 6. Honnêteté grade C (limites)

1. **Niveau capteur.** La diffusion du champ magnétique mélange les sources. Les groupes postérieur et antérieur ne sont qu'un substitut grossier des régions du papier, et la lecture par domaines fonctionnels (Fig. 4) n'est **pas testable** ici.
2. **Condition non confirmée.** On suppose PharmacoMEG enregistré au repos yeux fermés. La condition Music est absente, si bien que **H3 est hors de portée**.
3. **Réplication partielle, pas indépendante** : 15 des 17 participants (SUPPOSÉ), et les mêmes enregistrements. Un accord avec le papier ne vaut pas une réplication sur un nouvel échantillon.
4. **Pas d'ICA** (écart 1) : des artefacts oculaires ou cardiaques résiduels peuvent peser sur la puissance basse fréquence et sur HFD. Autoreject n'en retire qu'une partie.
5. **Exposition préalable** déclarée au §4bis : PR #26086 et PR #26118, une paire, sans valeur rapportée.
6. **Faible puissance statistique** : n = 15 paires, 30 échantillons pour le décodage. Un `INDÉTERMINÉ` ou un `INDÉCIS` sera souvent un manque de puissance et non une absence d'effet, et il se rapportera comme tel.
7. **Le pont suppose un fond en loi de puissance pure.** Le plancher de bruit blanc des capteurs n'y figure pas, d'où la garde (b) de P2.
8. **Erreurs sur les covariables.** `PPα_e` et `b_e` sont estimés sur des époques de 2 s, donc bruités. La régression sous-corrige, ce qui biaise P1 vers `SURVIT`. D'où le seuil exigeant S ≥ 0,5 et le bras d'appariement.
9. **Aucune phénoménologie n'est mesurée.** Le papier a recueilli des échelles subjectives dans le scanner (p. 3, Supplementary Fig. S1) et a régressé les mesures neuronales sur ces échelles (p. 5, Supplementary Figs. S6-S7). Le manifeste public ne contient que les 136 enregistrements MEG `.mat`, sans aucune échelle : cette régression ne peut pas être reproduite ici.

## 6bis. Amendement du 2026-12-22, avant exécution

**Aucune statistique LSD n'a été calculée à cette date**, et aucun fichier du dépôt PharmacoMEG n'a été ouvert pour écrire cet amendement. L'amendement vient de l'étalonnage et d'une répétition générale sur des données synthétiques, décrits dans [`lsd-pharmacomeg-calibration.md`](lsd-pharmacomeg-calibration.md).

### Ce qui l'a motivé

Le protocole a été joué en entier sur quinze sujets synthétiques, dans six mondes dont la cause est connue d'avance. Il s'y trompe de trois façons.

- **Quand seuls les rythmes s'affaiblissent**, il répond `DYNAMIQUE PROPRE` dans 8 des 16 répétitions, et jamais `EXPLIQUÉE PAR LA PUISSANCE`. P1 ne rend jamais `DISPARAÎT` : c'est le biais annoncé au §6, limite 8. La hausse passe donc à P2, que le pont ne peut pas expliquer puisqu'il ne contient aucun rythme (§6, limite 7), et elle devient un `EXCÈS`.
- **Quand seul le fond s'aplatit**, un plancher de capteur suffit à faire échouer P2 : `NON CONCLUSIF` dans 8 des 8 répétitions avec plancher, `APÉRIODIQUE` dans 8 des 8 sans plancher.
- **Quand rien ne change**, il répond `EXPLIQUÉE PAR LA PUISSANCE` dans 3 des 16 répétitions, parce que cette branche n'exige aucune hausse. La porte G2 du §4 écarterait ces cas sur les données réelles ; la répétition ne la joue pas.

Le premier cas est le plus grave, parce qu'il conclut à tort, et en faveur de la lecture la plus remarquable.

### Ce qui change

1. **Bibliothèque.** HFD est calculée avec `antropy ≥ 0.2.1`. Les versions antérieures oublient le dernier accroissement de chaque sous-série, ce qui surestime HFD d'environ 0,0026 pour Kmax = 18. Le pont et l'analyse emploient la même version.
2. **LZC.** Le compte de phrases se fait en temps linéaire, avec un résultat identique à celui d'`antropy.lziv_complexity`. La clause de repli de G1 sur le temps de calcul devient sans objet : LZC reste calculée sur la concaténation.
3. **Une mesure est ajoutée, P7**, sur le groupe postérieur. Elle partage la hausse de HFD entre trois causes, sans pont synthétique.
   - `HFD₁` et `HFD₂` désignent la dimension calculée sur les accroissements absolus et sur les accroissements quadratiques. La seconde se déduit entièrement du spectre de puissance. Leur différence est nulle pour un signal gaussien, à l'erreur d'estimation près.
   - **Part `pics`** : ce que change le remplacement des pics du placebo par ceux de la session LSD, à fond constant. **Part `fond`** : ce que change le remplacement du fond apériodique, plancher compris, à pics constants. Les deux ordres de remplacement sont moyennés. **Part `non spectrale`** : variation de `HFD₁ − HFD₂`. **Fermeture** : ce que les trois parts n'expliquent pas.
   - Une part est **porteuse** si sa médiane vaut au moins la moitié de la hausse médiane **et** si elle est positive à p < 0,05 (inversion de signe unilatérale).
   - `PICS`, `FOND` ou `NON SPECTRALE` : une seule part porteuse. `MIXTE` : aucune, ou plusieurs. `NON CONCLUSIF` : pas de hausse à p < 0,05, ou fermeture supérieure au quart de la hausse.
4. **Verdict sur la question du §3.** Les portes et leur ordre ne changent pas. Les quatre branches deviennent :

| Verdict amendé (v2) | Condition |
|---|---|
| `EXPLIQUÉE PAR LA PUISSANCE` | P7 `PICS` ∧ P6 `PUISSANCE` |
| `EXPLIQUÉE PAR L'APÉRIODIQUE` | P7 `FOND` ∧ P6 `APÉRIODIQUE` |
| `DYNAMIQUE PROPRE` | P7 `NON SPECTRALE` ∧ P1 `SURVIT` |
| `MIXTE` | P7 `MIXTE`, avec les trois parts rapportées |
| `NON CONCLUSIF` | toute autre combinaison |

### Ce qui ne change pas

Les données, le prétraitement, les portes et **toutes les bandes de P0 à P6** restent celles du §4. Le **verdict v1 sera calculé et publié à côté du verdict v2**, y compris s'ils se contredisent. Dans ce cas, le verdict v2 décide, et le désaccord est rapporté dans le même tableau.

### Ce que la répétition établit pour v2, et ce qu'elle n'établit pas

Dans les trois mondes à cause unique, les deux planchers réunis, la branche ouverte par P7 est la bonne dans 44 répétitions sur 48. Les quatre autres sont `NON CONCLUSIF`, toutes dans le monde de l'intermittence : elle ne nomme jamais une mauvaise cause. Dans le monde sans effet, elle reste fermée 16 fois sur 16.

1. **Un mélange est rarement nommé `MIXTE`.** Quand deux causes agissent ensemble, la règle de la moitié nomme la plus forte, et celle-ci peut changer avec le plancher du capteur. Les trois parts et la fermeture seront donc rapportées avec le verdict, quel qu'il soit.
2. **P6 n'est pas simulée.** La répétition porte sur quatre capteurs, sans carte. La confirmation exigée de P6 n'a donc pas été éprouvée.
3. **`NON SPECTRALE` ne désigne pas une cause cérébrale.** Une activité musculaire par bouffées produit la même signature. Le verdict `DYNAMIQUE PROPRE` se lit « la hausse n'est pas dans le spectre moyen », rien de plus.
4. **Le seuil d'une moitié est un choix**, fixé ici avant toute mesure sur les données LSD.
5. **G1 est moins exigeante qu'il n'y paraît.** Sur des bruits sans aucun rythme, la paramétrisation trouve un pic alpha dans un tiers des cas. Obtenir douze pics sur quatorze par hasard a alors moins d'une chance sur dix mille. Mais le taux varie avec la pente, et il atteint 60 % pour un exposant de 1 : la même chance monte à 4 %. La hauteur médiane du pic sera donc rapportée avec le décompte.
6. **La faisabilité sur `TGB_PLA` n'est pas encore mesurée.** Le serveur de Harvard Dataverse était indisponible le 2026-12-22. Cette mesure reste due avant le premier commit qui contient une statistique LSD.
7. **Un seul sujet hors du pont ferme P2.** Le pont est étalonné pour des exposants de 0,5 à 3 et n'extrapole pas. Dans une graine sur huit, avec plancher, l'exposant estimé d'un sujet descend sous 0,5 (0,463 dans le monde des rythmes affaiblis) : la hausse prédite du groupe n'est plus définie, et P2 rend `NON CONCLUSIF`. Ce comportement est conservé, aucun sujet n'est retiré pour l'éviter, et le nombre de sujets hors du pont sera rapporté. P7 n'emploie pas le pont : v2 n'est pas concernée.

## 6ter. Confirmation des auteurs — 2026-12-24, avant analyse

La réponse des auteurs, reçue le 2026-12-21 et rapportée sur [#20463](https://github.com/jsboige/CoursIA/issues/20463), confirme que les 15 paires publiques LSD/placebo sont des enregistrements des participants de leur étude. Elle supplante donc la mention « SUPPOSÉE, non établie » du §1 et la réserve correspondante du §6 : il s'agit d'une réplication partielle sur les mêmes enregistrements, non d'un échantillon indépendant.

Les auteurs précisent que la condition est **le repos**, très probablement yeux fermés : les yeux fermés restent à vérifier, et non confirmés. Le contrôle du pic alpha occipital sur les sessions placebo est une mesure **exploratoire**, sans rôle dans les portes ni les verdicts. La condition Musique et les deux participants manquants ne sont pas publics et les auteurs ne peuvent pas les partager ; H3 reste non mesurable ici.

Ils confirment la plage d'ajustement **1–120 Hz** pour le texte principal et **1–45 Hz** pour le supplément : elles correspondent respectivement au bras principal et au bras de robustesse déjà scellés. Le jeu IRM public `ds003059` comporte des anatomies T1, mais la correspondance entre ses identifiants et ceux de Dataverse manque ; toute analyse au niveau source exige cette clé et un nouveau protocole.

Cet amendement ne change **aucune bande, porte ni règle de verdict**. La faisabilité sur `TGB_PLA` reste à établir avant toute statistique LSD ; le présent amendement doit être fusionné avant cette statistique.

## 7. Ce qui suit

1. **Ce document, commité, est le scellé.** Toute modification se fait par amendement **pré-exécution**, horodaté dans ce fichier (§6bis, §6ter…). Après la première statistique LSD, aucune bande de P0 à P6 et aucun verdict ne change.
2. **Commit fils** : extension de lecture dans `ict/meg_fieldtrip.py` avec tests, courbe g(χ) et rapport de calibration commités **avant** toute statistique LSD. Le carnet d'exécution vient ensuite, comme marche de l'escalier `lentilles/` de la série (emplacement fixé par la PR #29474), avec les mesures agrégées par sujet dans `ict/results/lsd_pharmacomeg_results.json` (sous 512 Ko).
3. **Résultats** dans `docs/ict/lsd-pharmacomeg-resultats.md`, sur le précédent de [`adjonction-triade-cohesion-resultats.md`](adjonction-triade-cohesion-resultats.md) : le scellé n'est pas modifié, les écarts sont rapportés.
4. **Email aux auteurs** : il cite ce chemin. S'ils partagent la condition Music, les deux participants manquants ou les séries sources, ces données feront l'objet d'un **nouveau** scellé, pas d'un amendement de celui-ci.
5. Tout calcul fait après le scellé et non listé ici est étiqueté **exploratoire**.
6. Verdict rapporté sur [#20463](https://github.com/jsboige/CoursIA/issues/20463) et [#20298](https://github.com/jsboige/CoursIA/issues/20298), avec les mesures brutes par sujet.
7. **Spécificité, hors de ce scellé.** Le dépôt contient aussi trois autres contrastes molécule contre placebo : `KET` (18 paires), `PMP` (20 paires) et `TGB` (15 paires). Des empreintes par molécule calculées avec les mêmes instruments diraient si la signature LSD lui est propre ou commune à toute perturbation pharmacologique. Elles demanderont un scellé distinct. En attendant, `TGB_PLA` ne sert ici qu'à la calibration.

***

**Statut : SCELLÉ (v1) — 2026-12-01, AVANT toute statistique sur PharmacoMEG.**
**Amendement §6bis (v2) — 2026-12-22, AVANT toute statistique sur PharmacoMEG.**
**Amendement §6ter (v3) — 2026-12-24, AVANT toute statistique sur PharmacoMEG.**
