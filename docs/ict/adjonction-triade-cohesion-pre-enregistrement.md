# Pré-enregistrement — bras Cohésion de la triade de substrats (strate 2, Gray-Scott)

> **Grade C explicite.** Ce document **scelle** le protocole de l'expérience **AVANT toute
> exécution** : les seuils, les portes, le vocabulaire d'état et les branches de verdict sont
> figés ci-dessous, et aucune valeur mesurée n'est connue au moment où il est committé. Si une
> mesure contredit une prédiction, c'est la **prédiction** qui tombe — jamais le seuil.

**Cycle** : worker du 2026-11-28 (UTC). **Lane** : `myia-po-2023:CoursIA`.
**Issue** : [#8182](https://github.com/jsboige/CoursIA/issues/8182) — claim `[CLAIMED]` posé le
2026-11-28T22:43:59Z (commentaire `7246942030`), chemins bornés aux fichiers de ce bras.
**Arteria** : [#4588](https://github.com/jsboige/CoursIA/issues/4588), servie par l'étape que le
prototype nomme.

---

## 1. Source, organe, périmètre

Le prototype `docs/ict/strates-as-adjunctions-prototype.md` (sur `main`) formule en § 2.1 la
question du passage S1 → S2 :

> - **Adjonction candidate** : `Forgetful : Vect_{R}^{ReacDiff} → Set` (oublier la structure de réaction-diffusion, garder juste l'ensemble des concentrations ponctuelles) admet un adjoint à gauche `Free : Set → Vect_{R}^{ReacDiff}` qui construit le **champ libre** sur un ensemble discret.
> - **Capacité nouvelle** : la *localité* (un point du substrat n'agit que sur ses voisins) —
>   c'est précisément ce que le `∮` (« shape ») de Schreiber formalise comme **cohésion**
>   (Cohesion `∮⊣♭⊣♯`).
> - **Test falsifiable sur S1 → S2** : une strate S1 "périodisée" sur réseau 2D, à fort
>   couplage, doit exhiber des structures dissipatives (Turing) qui sont **strictement
>   invisibles** dans la lecture S1 markovienne. La prédiction chiffrée est à pré-enregistrer
>   (cf. §4).

et en § 5(c) :

> une **triade de substrats** (S1+S2+S3 ou S2+S3+S4 ou S⊥+S2+S5) serait nécessaire pour
> discriminer « adjonction » de « simple augmentation de capacité ».

La PR sœur #29214 (ouverte au moment de ce scellé) ajoute au prototype une § 4.3 qui exécute le
**premier** bras (Élasticité, sur `ict.inhibited_action`) et une § 7(e) qui demande les **deux
bras restants** : **Cohésion** (localité, morphogenèse) et **Solidité** (obstruction au
recollement). Ce document scelle le **deuxième** bras ; la Solidité reste libre.

**Substrat** : `ict.reaction_diffusion` (Gray-Scott, ICT-9), **invoqué par import et non
modifié**. C'est l'organe natif de la morphogenèse de la série ; il n'est pas réimplémenté ici.
L'expérience ne fait qu'une chose : **remplacer l'opérateur de couplage** qu'il emploie, à
système, condition initiale, paramètres et horizon par ailleurs identiques.

**Ancrages chiffrés** — sorties committées d'`ICT-09-AgencyRegeneration-Python.ipynb` (données
antérieures à ce bras, pas une mesure de ce bras) : grille 96×96, germe 12, 6000 pas,
« Structure (variance spatiale de V) du motif formé : 0.00950 » ; à 8000 pas, « monde A =
0.01330 | monde B = 0.00000 » (réaction-diffusion contre diffusion pure) ; « structure passive de
la zone : 0.000003 soit 0.03 % de la référence locale ». Ces valeurs servent à **placer** deux
seuils (§ 5.1), jamais à conclure.

**Ce que ce bras ne touche pas** : `docs/ict/strates-as-adjunctions-prototype.md`,
`ict/adjonction_triade_elasticite.py` et son test et son artefact de résultats (tous portés par
#29214), `ict/reaction_diffusion.py` (organe, inchangé). Le seul fichier partagé modifié est
`docs/ict/README.md` (une ligne de table).

---

## 2. Question posée, opérationnalisée

La lecture **S1** du substrat est la même chimie **privée de toute structure spatiale** : chaque
point évolue seul, sans couplage. La lecture **S2** est le couplage de voisinage. Le test du
prototype demande que la structure soit *strictement invisible* en S1 et présente en S2.

Forme exécutable retenue : quatre intégrations du **même** système, qui ne diffèrent que par
l'opérateur de couplage `C` — même arité (quatre sources), même coefficient d'ancrage (4), même
somme nulle, même schéma, même condition initiale, même horizon. La **capacité est donc tenue
constante** : ce qui varie est la **topologie** des quatre sources. Les trois opérateurs non
locaux servent de contrôles de capacité ; le quatrième est la lecture S1.

Question tranchée : *la signature structurée survit-elle à la seule suppression de la
localité ?* Si oui, la capacité seule l'explique ; si non, elle est portée par la cohésion.

---

## 3. Dispositif scellé

### 3.1 Équations et schéma

Le couple de Gray-Scott, sur une grille `n × n` à bords périodiques, pas d'Euler explicite
`dt = 1` :

```text
réaction        = U · V · V
U(t+1) = clip01( U + dt · ( Du·C(U) − réaction + F·(1 − U) ) )
V(t+1) = clip01( V + dt · ( Dv·C(V) + réaction − (F + k)·V ) )
```

avec `F = 0.0367`, `k = 0.0649`, `Du = 0.16`, `Dv = 0.08`, `dt = 1.0` (régime « taches
mitotiques » de Pearson, celui que la docstring de l'organe documente), `clip01` sur `[0, 1]`
après chaque pas. Conditions de stabilité : `Du·dt/dx² = 0.16 ≤ 0.25` (organe) et
`4·Dv·dt = 0.32 ≤ 1` (équation (4.2) ci-dessous).

### 3.2 Les quatre bras (seul `C` change)

| Bras | `C(x)_i` | Topologie |
|---|---|---|
| `local` | `Σ_{j ∈ N(i)} x_j − 4·x_i` | les quatre voisins orthogonaux sur le tore — **c'est `ict.reaction_diffusion.laplacian`, appelée par import** |
| `rewired` | `((x_a + x_b) + (x_c + x_d)) − 4·x_i` | quatre sources tirées au hasard dans la grille, **fixées** pour l'exécution |
| `mean_field` | `4·⟨x⟩ − 4·x_i` | champ moyen global, `⟨x⟩` = moyenne **exactement arrondie** du champ |
| `s1_uncoupled` | `0` | aucun couplage : la lecture S1 markovienne |

Précisions scellées :

- **Tirage de `rewired`** : `numpy.random.default_rng([seed, 8182])` puis
  `integers(0, n*n, size=(n, n, 4), dtype=int64)`, une seule fois par exécution. Le tirage est
  indépendant du flux qui produit la condition initiale. Un lien vers soi-même est possible
  (probabilité `4/n²` par cellule) et sans effet de bord : il laisse la somme nulle et
  n'ajoute aucune source.
- **Somme des quatre termes écrite explicitement** (`((a+b) + (c+d))`), jamais une réduction
  `sum(axis=…)` : l'ordre d'addition est ainsi entièrement spécifié, identique sur toute
  plateforme.
- **Moyenne exacte** du bras `mean_field` : `math.fsum` sur les `n²` valeurs divisée par `n²`.
  C'est la seule réduction qui entre dans la dynamique ; son arrondi est exact et indépendant de
  l'ordre, donc le bras est bit-à-bit reproductible entre plateformes.
- **Aucun bras n'a le droit d'être « moins cher »** : les trois opérateurs non locaux coûtent au
  moins l'opérateur local (quatre accès, trois additions, une multiplication), et l'accord
  `rewired` ≡ `local` **quand les sources tombent sur les quatre voisins** est vérifié
  bit-à-bit par un test (contrôle positif de la famille d'opérateurs : même capacité, seule la
  topologie diffère).

### 3.3 Condition initiale

`GrayScott().seed(n=n, block=s, rng=numpy.random.default_rng(seed))` — l'organe, par import :
substrat saturé, germe carré central de côté `s` (`U = 0.50`, `V = 0.25`), bruit `0.02` sur les
deux champs, puis `clip01`.

### 3.4 Paramètres, graines, horizon

| Paramètre | Valeur scellée |
|---|---|
| grille `n` | `96` |
| germe `s` (étude principale) | `12` (taille publiée de l'organe et d'ICT-09) |
| horizon `T` | `6000` pas (horizon des ancrages committés) |
| graines (étude principale) | `(0, 1, 7, 42, 99)` |
| balayage de taille | `s ∈ {4, 12, 32, 64, 80, 96}`, graines `(0, 42)` |
| pas du contrôle de l'organe (G1) | `200` |

### 3.5 Exécution unique, pas de réglage

Chaque ligne de résultat est produite par **une** exécution, sans réglage intermédiaire, sans
recalibrage de bande, sans retrait de graine. Les paramètres ci-dessus sont les seuls degrés de
liberté ; tout écart est un défaut du protocole, pas une variante.

---

## 4. Certificat d'extinction (théorème, pas un seuil)

Soit `v_c = F + k = 0.1016`. On note `M = max(V)` sur la grille après un pas.

**Hypothèses.** (i) `U ∈ [0, 1]` après `clip01` ; (ii) l'opérateur s'écrit
`C(x)_i = Σ_j w_ij·x_j − c·x_i` avec `w_ij ≥ 0`, `Σ_j w_ij ≤ c` et `c·Dv·dt ≤ 1` ; les quatre
bras satisfont (ii) avec `c = 4` (et `c = 0`, `w = 0` pour `s1_uncoupled`) ; (iii) `dt = 1`.

**Preuve discrète** (en arithmétique exacte ; le schéma exécuté en est l'arrondi flottant, au même
titre que la condition de stabilité `Du·dt/dx² ≤ 0.25` que documente l'organe). Soit une cellule
`j`, `m = V_j ≤ M`.

1. `C(V)_j = Σ_i w_ji·V_i − c·V_j ≤ c·M − c·m = c·(M − m)` : chaque source vaut au plus `M`,
   chaque poids est positif, leur somme est au plus `c`.
2. Si `m ≤ v_c` : la réaction `m²·U_j ≤ m² ≤ v_c·m` (car `U_j ≤ 1`), donc
   `m²·U_j − v_c·m ≤ 0`.
3. D'où `V_j(t+1) ≤ m + dt·c·Dv·(M − m) = (1 − dt·c·Dv)·m + dt·c·Dv·M`, combinaison convexe
   de `m` et `M` dès que `dt·c·Dv ≤ 1` ; puis `clip01` n'augmente pas une valeur déjà `≤ M ≤ 1`.
   Donc `V_j(t+1) ≤ M`.

La borne vaut pour toute cellule `j`, donc `M(t+1) ≤ M(t)` : **dès que `max(V) ≤ v_c`, le
maximum est non croissant**. Pour `s1_uncoupled` (`c = 0`), l'étape 3 se réduit à
`V_j(t+1) ≤ m`.

**Conséquences scellées.**

- (4.1) **`ÉTEINT` est un état irréversible** : la classification se lit sur le premier pas où
  `max(V) ≤ v_c`, et non sur une petite constante arbitraire. Un état éteint ne peut pas
  revivre.
- (4.2) L'**arrêt anticipé** est légitime : on arrête l'intégration au premier pas certifié et on
  enregistre `steps_run` et `extinguished_at`. Cet arrêt ne peut modifier aucune classification.
  Le bras `s1_uncoupled`, qui décroît vite, en profite ; les autres vont en général au bout.
- (4.3) Le certificat ne dépend **pas** de la topologie, seulement de l'arité, de la positivité
  et de la somme nulle — c'est précisément ce qui rend les quatre bras comparables.

### 4.2 Le réacteur mélangé : ce qui est prouvé, et ce qui ne l'est pas

Pour `mean_field`, la moyenne du champ suit, à l'arrondi près, le réacteur parfaitement mélangé
`dU/dt = −UV² + F(1−U)`, `dV/dt = UV² − v_c·V`. Trois faits, en temps continu :

- aucun état de repos à `V > 0` : `U·V = v_c` et `F(1−U) = v_c·V` donnent
  `v_c·V² − F·V + F·v_c = 0`, de discriminant `F² − 4·F·v_c² < 0` (car `F = 0.0367 < 4·v_c² = 0.0413`) ;
- les deux nullclines ne se croisent pas dans le quadrant ouvert : celle de `U`
  (`V² = F(1−U)/U`) est **strictement en dessous** de celle de `V` (`V = v_c/U`) partout, car
  `U(1−U) ≤ 0.25 < v_c²/F = 0.281` ;
- une orbite périodique du plan entoure un point fixe (indice) : il n'y en a aucun à `V > 0`, et
  le seul, `(1, 0)`, est un nœud stable sur le bord `V = 0`. Poincaré–Bendixson conclut : dans
  le système **continu**, `V → 0` pour toute trajectoire du quadrant.

Ce théorème porte sur le système continu **moyenné**. Le bras exécuté en est la discrétisation
d'Euler à `dt = 1`, sur un champ qui n'est homogène qu'approximativement (bruit initial) :
l'extinction du bras en est la **prédiction**, pas un théorème. Elle est mise à l'épreuve en
sur-critique (§ 6), là où le réacteur mélangé **allume** réellement `V` : si la signature y
apparaissait, le verdict serait `REPRODUCED_BY_CAPACITY_ALONE`. Le contrôle a donc les moyens de
contredire la prédiction — c'est ce qui le rend honnête.

---

## 5. Vocabulaire d'état et signature

Pour chaque exécution, sur l'état atteint (`T` = horizon, ou pas d'arrêt certifié) :

| État | Définition scellée |
|---|---|
| `EXTINCT` | certificat (4.1) : `max(V) ≤ v_c` à un pas quelconque |
| `SUSTAINED` | non éteint **et** `⟨V⟩ ≥ 5·10⁻³` |
| `RESIDUAL` | non éteint **et** `⟨V⟩ < 5·10⁻³` (résidu localisé qui ne meurt pas) |

**Signature** — `SIGNATURE ⟺ SUSTAINED ∧ STRUCTURED`, avec `STRUCTURED` défini par les trois
critères suivants, tous requis :

| Critère | Seuil scellé | Sens |
|---|---|---|
| `cv = écart-type(V) / moyenne(V)` | `≥ 0.5` | hétérogénéité : un champ uniforme a `cv ≈ 0` |
| `ρ₁` = autocorrélation spatiale de décalage 1, moyenne des deux axes | `≥ 0.8` | cohérence spatiale : un champ brassé ou bruité a `ρ₁ ≈ 0` |
| `n_spots` = composantes 4-connexes de `V > v_c/2`, aire `≥ 4` cellules, **sur le tore** | `2 ≤ n_spots ≤ 256` | motif : ni une tache unique, ni de la poussière |

Deux de ces observables sont celles de l'organe `ict.agency` : `Var` est `ict.agency.structure`
(`np.var`), `ρ₁` est `ict.agency.spatial_autocorrelation` (décalage 1, moyenne des deux axes,
bords périodiques). Le banc les recalcule avec des sommes exactement arrondies (`math.fsum`) :
même définition mathématique, arrondi indépendant de l'ordre de sommation, et un test vérifie
l'accord avec les deux fonctions de l'organe (`rel = 1e-12`). Le seuil `0.8` sépare les deux
situations committées d'ICT-09 : le motif réel donne `0.91` à cette observable, un bruit apparié
en variance `0.00`.

`n_spots` compte les composantes 4-connexes du masque **sur le tore** : étiquetage 4-connexe de
la fenêtre (`scipy.ndimage.label`), puis fusion des étiquettes qui se touchent à travers les
quatre coutures du tore (cellules `(0, j)` et `(n−1, j)`, `(i, 0)` et `(i, n−1)`, toutes deux
dans le masque) ; une composante d'aire inférieure à quatre cellules n'est pas comptée.

### 5.1 Pourquoi `5·10⁻³` (et pourquoi ce n'est pas le discriminant)

Au germe et à l'horizon publiés, la sortie committée d'ICT-09 donne `Var(V) = 0.00950` ; les
variances locales du même carnet (référence locale d'un quadrant `0.010895`, zone réparée
`0.01330`) sont du même ordre. Pour un champ positif de maximum `M ≤ 1` (le `clip01` de
l'organe), l'inégalité de Bhatia–Davis donne `Var ≤ (M − μ)·μ ≤ μ`, donc `μ ≥ 0.00950`. Le
plancher de maintien est posé **à `5·10⁻³`**, soit un peu moins de la moitié de cette borne : il
sert à écarter la poussière numérique, pas à
discriminer un motif d'un autre. Le discriminant est le **trio de structure** (`cv`, `ρ₁`,
`n_spots`) — un champ uniforme peut franchir le plancher de moyenne sans jamais être structuré,
et il est alors correctement classé `SUSTAINED` **sans** signature.

### 5.2 Ce que la signature ne prétend pas mesurer

`cv`, `ρ₁` et `n_spots` sont des observables géométriques ; elles ne mesurent ni la stabilité
temporelle du motif, ni sa reproductibilité à travers les graines (celle-ci est rapportée par le
compte de graines, § 7), ni une quelconque quantité causale. Un motif « structuré » au sens de ce
document est un état spatial hétérogène, corrélé localement, composé de plusieurs taches.

---

## 6. Balayage de taille et contrôle en sur-critique

Le germe de côté `s` occupe une fraction `f = (s/n)²` de la grille. Pour le réacteur mélangé,
l'allumage demande `U·V > v_c` à l'instant initial, soit `(1 − 0.5·f)·(0.25·f) > 0.1016` :

- `g(f) = 0.25·f − 0.125·f²` croît sur `[0, 1]` et culmine à `g(1) = 0.125` ;
- `g(f) = 0.1016` a pour racine utile `f_c = 0.5673`, d'où `s_c = n·√f_c = 72.3` ;
- `s = 80` : `f = 0.694`, `g = 0.113` (**sur-critique**, marge `+11,5 %`) ;
- `s = 96` : `f = 1`, `g = 0.125` (**sur-critique**, marge `+23,0 %`) ;
- `s = 64` : `f = 0.444`, `g = 0.086` (sous-critique, marge `−15,0 %`).

Le balayage couvre `s ∈ {4, 12, 32, 64, 80, 96}` aux graines `(0, 42)`, pour les quatre bras
(le bras `mean_field` aux tailles `{12, 80, 96}`, les autres à toutes les tailles). Il sert à
deux choses, scellées comme telles :

1. **donner sa chance au contrôle** : à `s ∈ {80, 96}`, un réacteur mélangé *allume* réellement
   `V` ; si la signature y apparaissait, le verdict serait `REPRODUCED_BY_CAPACITY_ALONE` ;
2. **rapporter la réponse en dose** du porteur (`local`) et du contrôle creux (`rewired`) : la
   présence d'un motif qui ne tiendrait qu'à une taille de germe serait un artefact, et cela se
   voit ici.

Le balayage est **rapporté**, il n'est pas une porte — sauf la porte G7, qui ne porte que sur
les tailles sur-critiques.

---

## 7. Portes scellées

| Porte | Contenu | Règle de franchissement |
|---|---|---|
| **G1** | l'organe est le même : pas générique du bras `local` contre `GrayScott.step`, 200 pas, même germe | égalité **bit-à-bit** des deux champs |
| **G2** | le porteur soutient | `SUSTAINED` sur `≥ 4` des 5 graines |
| **G3** | le porteur est structuré | `SIGNATURE` sur `≥ 4` des 5 graines |
| **G4** | la lecture S1 est aveugle | `EXTINCT` sur `5/5` graines |
| **G5** | le champ moyen ne porte pas la signature | pas de `SIGNATURE` sur `5/5` graines |
| **G6** | le recâblage creux ne porte pas la signature | pas de `SIGNATURE` sur `5/5` graines |
| **G7** | les contrôles non locaux en sur-critique ne portent pas la signature | `mean_field` **et** `rewired`, à `s ∈ {80, 96}` × graines `(0, 42)` : aucune `SIGNATURE` sur les `8` exécutions |
| **G8** | l'organe est le même sur tout l'horizon : bras `local`, `s = 12`, graine `0`, `6000` pas contre `GrayScott.run` | égalité **bit-à-bit** des deux champs |

Le compte de graines franchissant chaque porte est publié (`pass_counts`), y compris quand la
porte échoue : un 3/5 et un 0/5 ne disent pas la même chose.

---

## 8. Verdicts — trois niveaux, disjoints

### 8.1 Niveau opérationnel (la question du bras)

Branches **exhaustives et disjointes**, évaluées dans cet ordre :

| Condition | Verdict |
|---|---|
| `¬G1 ∨ ¬G8` | `ORGAN_PIN_FAILED` — **échec d'instrument**, aucun verdict scientifique |
| `¬G2` | `NOT_REPRODUCED_WITHIN_HORIZON` |
| `¬G3` | `SIGNATURE_NOT_OBSERVED` |
| `¬G4` | `S1_READING_NOT_BLIND` |
| `G5 ∧ G6 ∧ G7` | `CARRIED_BY_COHESION` |
| sinon | `REPRODUCED_BY_CAPACITY_ALONE` |

`ORGAN_PIN_FAILED` n'est pas un résultat sur le monde : c'est la constatation que l'instrument ne
mesure pas ce qu'il prétend, et il ne se requalifie pas en verdict négatif.

### 8.2 Niveau de la spécification (§ 2.1 du prototype)

| Condition | Verdict |
|---|---|
| `¬G1 ∨ ¬G8` | `NOT_MEASURED` |
| `G3 ∧ G4` | `SUPPORTED_SPECIFICATION` |
| sinon | `FALSIFIED_SPECIFICATION` |

La spécification testée est étroite : *la lecture S2 exhibe une structure soutenue, et la lecture
S1 ne la voit pas*. `SUPPORTED_SPECIFICATION` ne dit **rien** de l'existence d'une adjonction.

### 8.3 Niveau de la triade

`arms_executed = 2` sur `3` (Élasticité par #29214, Cohésion ici ; Solidité non exécutée),
`status = INCOMPLETE_2_OF_3_ARMS_EXECUTED`, `categorical_adjunction = NOT_ESTABLISHED`. Le
verdict de l'Élasticité n'est **pas** lu ici : il vit dans l'artefact de #29214, et ce bras ne
dépend pas d'une PR ouverte. La triade n'est pas complète, et rien dans ce document ne prétend
qu'elle le soit.

---

## 9. Prédictions directionnelles (non contraignantes)

Elles ne sont pas des portes ; se tromper ici n'invalide rien, et c'est écrit avant.

- **P-a** — `local` à `s = 12` soutient et porte la signature sur la majorité des graines (le
  régime « taches mitotiques » est celui de l'organe, et l'ancre committée mesure une variance
  non nulle à cet horizon).
- **P-b** — `s1_uncoupled` est éteint à toutes les tailles, y compris `s = 96` où le germe
  couvre la grille : sans couplage, la seule hétérogénéité possible est le bruit initial, et il
  ne survit pas.
- **P-c** — `mean_field` s'éteint à toutes les tailles, y compris en sur-critique. La prédiction
  s'appuie sur le théorème continu (§ 4.2) ; elle n'est pas certaine pour la discrétisation à
  `dt = 1`, et c'est précisément pour cela qu'elle est écrite comme prédiction.
- **P-d** — `rewired` ne porte pas la signature ; son issue (extinction ou résidu brassé) n'est
  **pas** prédite. C'est le contrôle dont le résultat est le plus ouvert : un recâblage aléatoire
  de même arité est un expanseur, et rien n'interdit a priori qu'il soutienne quelque chose.
- **P-e** — `local` à `s = 4` s'éteint (germe trop petit pour amorcer), et le balayage montre une
  réponse en dose du porteur entre `s = 4` et `s = 96`.
- **P-f** — aucun bras ne produit de motif *sans* hétérogénéité spatiale : un état `SUSTAINED`
  mais non `STRUCTURED` est possible (résidu), jamais une `SIGNATURE` sur un champ uniforme.

---

## 10. Reproductibilité, artefacts, re-vérification

- **Artefact** : `ict/results/adjonction_triade_cohesion_results.json`, committé, contenant le
  protocole, les lignes de l'étude principale, la table du balayage, les portes, les comptes de
  graines et les verdicts des trois niveaux.
- **Test** : `ict/tests/test_adjonction_triade_cohesion.py` — fixe l'organe (G1, G8), vérifie les
  branches de verdict sur les combinaisons de portes, vérifie que `rewired` avec la topologie des
  quatre voisins coïncide bit-à-bit avec `laplacian`, et compare l'artefact committé à une
  exécution fraîche (`rel = 1e-12`, `abs = 1e-15` — convention de la série). Il vérifie aussi que
  la table du balayage reproduit **exactement** les lignes de l'étude principale à `s = 12` : deux
  chemins de code, un seul résultat.
- **Déterminisme** : les bras `local`, `rewired` et `s1_uncoupled` n'emploient que des opérations
  élément par élément (sommes de quatre termes écrites, indexation, `roll`, `clip`) : leurs
  trajectoires sont indépendantes de l'ordre de sommation. Le seul bras à réduction est
  `mean_field`, et sa moyenne est calculée par `math.fsum` (arrondi exact). Ce sont ces deux
  choix qui rendent la comparaison de l'artefact committé à une exécution fraîche rejouable sur
  une autre plateforme, sans quoi un écart d'un ulp sur une moyenne réinjectée 6000 fois
  pourrait s'amplifier. Les observables de l'artefact (moyenne, variance, `ρ₁`) sont calculées
  de la même façon, et le nombre de taches est entier : l'artefact entier est déterministe.
- **Ordre tenu** : le scellé est committé **avant** la première exécution ; l'organe, l'artefact
  et le test viennent après. L'historique git en porte la preuve.
- **Cliquet de collection** : le nombre d'items ajoutés par le test est mesuré sur l'arbre de la
  PR et reporté dans `matrix.test-floor` de `.github/workflows/ict-tests.yml`, dans la même PR.

---

## 11. Ce que ce bras n'établit pas

1. **Aucune adjonction catégorielle.** `Free ⊣ Forgetful` reste une lecture : ce bras mesure une
   différence de comportement entre deux couplages, pas une propriété universelle.
2. **Rien sur la triade complète.** Un bras sur trois exécuté ici ; la Solidité manque, et le
   verdict de l'Élasticité n'est pas lu.
3. **Un seul substrat, un seul régime.** Gray-Scott aux paramètres de Pearson, sur réseau 2D
   périodique. Un autre régime (`F`, `k`), un autre substrat de morphogenèse, ou une autre
   géométrie (bords absorbants, réseau non carré) ne sont pas couverts.
4. **Un horizon borné.** « Éteint » est certifié ; « soutenu » et « structuré » le sont **à 6000
   pas**. Un motif qui s'effondrerait après n'est pas distingué.
5. **Le certificat porte sur la famille d'opérateurs à poids positifs de somme nulle.** Un
   couplage non conservatif (poids négatifs, source externe) sortirait de la preuve de § 4.
6. **Les observables sont géométriques** (§ 5.2) : `cv`, `ρ₁`, `n_spots` ne mesurent ni la
   stabilité temporelle, ni la causalité, ni l'intégration.
7. **Un verdict négatif serait borné au même titre** : `NOT_REPRODUCED_WITHIN_HORIZON` ne dirait
   pas que la localité ne peut rien porter, mais qu'elle n'a rien porté ici, à cet horizon, avec
   ces observables.

---

## 12. Ordre d'exécution

1. Committer **ce document** (+ sa ligne dans `docs/ict/README.md`). Aucune exécution avant.
2. Écrire l'organe `ict/adjonction_triade_cohesion.py` (bras, diagnostics, portes, verdicts).
3. Exécuter le banc, produire `ict/results/adjonction_triade_cohesion_results.json`.
4. Écrire `ict/tests/test_adjonction_triade_cohesion.py`, exécuter la suite du package, relever
   le compte d'items et ajuster le cliquet de collection.
5. Écrire `docs/ict/adjonction-triade-cohesion-resultats.md` (+ sa ligne dans le README) en
   rapportant les mesures **telles quelles**, verdicts et limites compris. Une prédiction fausse
   s'y écrit comme fausse.
