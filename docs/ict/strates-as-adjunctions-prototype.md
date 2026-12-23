# Strates ICT comme adjonctions — prototype grade C

> **Grade C explicite.** Ce document est un **prototype** de la conjecture posée en jalon 3 de [#8182](https://github.com/jsboige/CoursIA/issues/8182) (TOE ↔ conscience, carrefour Jaimungal) : *chaque strate ICT = acquisition d'une adjonction que la précédente n'a pas*. **Gated sur [#7738](https://github.com/jsboige/CoursIA/issues/7738) (tresse conceptuelle, CLOSED 2026-08-06)** — c'est-à-dire que la tresse a livré son cadrage (Thom/Grothendieck/Schmidhuber/Friston) au point où poser la conjecture est légitime. **Ce prototype n'est pas une preuve**, c'est une **forme** qui se laisse réfuter empiriquement sur substrat.
>
> Issue de veille : [#8182](https://github.com/jsboige/CoursIA/issues/8182). PR du prototype : [#13580](https://github.com/jsboige/CoursIA/pull/13580) ; bras Elasticité § 4.3 : PR [#29214](https://github.com/jsboige/CoursIA/pull/29214) ; bras Cohésion § 4.4 : PR [#29263](https://github.com/jsboige/CoursIA/pull/29263).

## 1. La conjecture, en une phrase

Soit la séquence verticale de strates ICT — **S1 (auto-organisation, tri)**, **S2 (morphogenèse, Gray-Scott)**, **S3 (agents réactifs, Axelrod)**, **S4 (agents situés/inhibés, Laborit)**, **S5 (LLM, transformeur)** —, augmentée de la jambe transverse de la tresse (`#7738`) : **S⊥ (cohomologie Čech)**, **S↔ (Friston FEP)**, **S≈ (Schmidhuber MDL)**. **Conjecture** : *chaque strate `S_{k+1}` ajoute à `S_k` au moins une **adjonction** au sens catégoriel (un foncteur `L ⊣ R`, ou une triple d'adjoints) qui manquait à `S_k` ; cette adjonction est **interne** au substrat (elle code une capacité cognitive/calculatoire nouvelle) et **externe** au vocabulaire modal de Schreiber (Cohesion `∮⊣♭⊣♯` / Elasticity `Re⊣ℑ⊣&` / Solidity `⇉⊣⇝⊣Rh` — [nLab Perì Pantheōrías](https://ncatlab.org/schreiber/show/Per%C3%AC+Panthe%C5%8Dr%C3%ADas)).*

Dit autrement : la progression verticale d'ICT n'est pas une *liste* de substrats de complexité croissante, c'est une **dérivation** où chaque strate se construit depuis la précédente par adjonction d'une structure catégorielle qui n'était pas disponible.

## 2. Trois adjonctions plausibles, à titre d'exemple

### 2.1 S1 → S2 : adjonction **Free ⊣ Forgetful** (auto-organisation → morphogenèse)

- **S1** (tri auto-organisé par bulle de Voronoï, Boltzmann simple) : la dynamique est markovienne, l'état interne est un point dans un espace métrique, l'**observation** est un clustering. Catégorie naturelle : `Set` ou `Met`. Pas de notion de *pattern* local persistant.
- **S2** (Gray-Scott, Turing patterns) : un **champ scalaire 2D** `(u, v)(t, x, y)` admet une dynamique de réaction-diffusion. La catégorie naturelle devient `Vect_{R}^{ReacDiff}` (foncteurs vers les champs) où la morphogenèse est une **limite** de cocycle.
- **Adjonction candidate** : `Forgetful : Vect_{R}^{ReacDiff} → Set` (oublier la structure de réaction-diffusion, garder juste l'ensemble des concentrations ponctuelles) admet un adjoint à gauche `Free : Set → Vect_{R}^{ReacDiff}` qui construit le **champ libre** sur un ensemble discret.
- **Capacité nouvelle** : la *localité* (un point du substrat n'agit que sur ses voisins) — c'est précisément ce que le `∮` (« shape ») de Schreiber formalise comme **cohésion** (Cohesion `∮⊣♭⊣♯`).
- **Test falsifiable sur S1 → S2** : une strate S1 "périodisée" sur réseau 2D, à fort couplage, doit exhiber des structures dissipatives (Turing) qui sont **strictement invisibles** dans la lecture S1 markovienne. La prédiction chiffrée est à pré-enregistrer (cf. §4).

### 2.2 S3 → S4 : adjonction **Forgetful ⊣ Free** sur la politique (Axelrod → Laborit)

- **S3** (Axelrod, jeux itérés) : la politique est une fonction `pol : State → Action` — un morphisme dans `Set^{State × Action}`. Pas de coût d'inhibition, pas d'état interne physiologique.
- **S4** (Laborit, animat inhibé ICT-12/12d) : l'agent a un état interne `i = (faim, peur, inhibition)` et la politique devient `pol : (State, i) → Action` où `i` est mis à jour par une dynamique physiologique.
- **Adjonction candidate** : `Forgetful : Set^{State × i × Action} → Set^{State × Action}` (oublier l'état interne) admet un adjoint à droite `Free : Set^{State × Action} → Set^{State × i × Action}` qui construit l'état interne *canonique* (le moins informatif qui rende la politique cohérente).
- **Capacité nouvelle** : l'**inhibition comme mécanisme négatif distinct de l'incapacité** (cf. case 8 `ICT-30` du tableau de dissociation). C'est précisément l'**Elasticity** de Schreiber (`Re⊣ℑ⊣&`) : le rapport entre le réel, l'imaginaire et la modalité d'action.
- **Test falsifiable sur S3 → S4** : un agent Axelrod "augmenté d'un état interne nutrition" doit exhiber une dette d'inhibition mesurable quand on lui retire la capacité d'agir, dette **strictement nulle** sur Axelrod pur. ICT-30 (`docs/ict/dissociations-matrix.md`) teste cette case et la confirme déjà partiellement.

### 2.3 S⊥ (Čech cohomologie) : adjonction **Const ⊣ Γ** (Global sections — Presheaf constant)

- **Substrat transversal** : à toute strate `S_k` on peut attacher un **site** (catégorie des ouverts d'observation) et un **faisceau** (sections locales = mesures ICT-15d, cf. `../../MyIA.AI.Notebooks/IIT/ICT-Series/ICT-11-Capstone-PhiFK/ICT-15d-CechObstruction-Python.ipynb`).
- **Adjonction candidate** : `Γ : Sh(X) → Set` (sections globales) admet un adjoint à gauche `Const : Set → Sh(X)` (préfaisceau constant).
- **Capacité nouvelle** : l'**obstruction** au recollement, mesurée par `H¹(X, F) ≠ 0`. C'est précisément la **Solidity** de Schreiber (`⇉⊣⇝⊣Rh`) : le rapport entre le vide, l'horizon et le rythme qui tient ensemble.
- **Test falsifiable** : `ICT-15d` a déjà livré la mesure `s2/s1, cob, rank` sur 4 substrats avec verdict `NON_TRIVIAL` (cf. `dissociations-matrix.md` § ICT-15d-corr). La réserve « mesure **SVD-dominée** » est **levée** au 2026-11-04 : `cech_obstruction_verdict()` décide désormais sur le cocycle, et `axelrod` rend bien `TRIVIAL` (cf. `dissociations-matrix.md` § ICT-15d-corr § 3) — la contre-épreuve se comporte comme une contre-épreuve. Ce qui reste ouvert n'est pas l'instrument mais le **reliquat** : un taux de discrimination sur quatre substrats d'une seule série soutient « le verdict discrimine sur ce panel », pas « Čech discrimine les substrats » — la claim reste une **hypothèse**, statut inchangé. Le discriminant falsifiable : *est-ce que la cohomologie Čech **distingue** un substrat cohérent d'un substrat incohérent mieux que ne le ferait une mesure scalaire agrégée ?* — à pré-enregistrer.

## 3. Cohesion / Elasticity / Solidity — les trois adjonctions de Schreiber, mappées sur ICT

Urs Schreiber, dans *Perì Pantheōrías* (nLab, 2025-03-08), pose trois triplets d'adjoints comme vocabulaire modal de la physique dérivée :

| Triplet Schreiber | Sémantique physique | Mapping ICT plausible | Test substrat |
|---|---|---|---|
| **Cohesion** `∮ ⊣ ♭ ⊣ ♯` | Forme (shape) qui se ramasse depuis le diffus | La localité d'un substrat (S1 → S2) : la réaction-diffusion comme cohesion | Turing patterns émergent à fort couplage |
| **Elasticity** `Re ⊣ ℑ ⊣ &` | Réel / Imaginaire / modal | L'inhibition (S3 → S4) : ce qui aurait pu être fait mais ne l'est pas | ICT-30 dette d'inhibition (déjà confirmé partiellement) |
| **Solidity** `⇉ ⊣ ⇝ ⊣ Rh` | Vide / horizon / rythme | L'obstruction cohomologique (S⊥) : ce qui ne se recolle pas | ICT-15d Čech discriminant |

**Conjecture forte** : *les trois triplets de Schreiber sont les adjonctions qui, ajoutées successivement à un substrat markovien S1, construisent S2 (cohésion), S4 (élasticité), S⊥ (solidité) — les trois jambes de la tresse sont des adjonctions, pas des « analogies »*. Cette conjecture est **plus forte** que le prototype ci-dessus : elle identifie la séquence modale de Schreiber à la séquence verticale d'ICT.

**Ce que ce n'est pas** : Schreiber pose ces triplets au grade A d'une physique dérivée (SUGRA 11D, M-théorie). ICT les pose au grade C documentaire (cf. [`grothendieckian-lens.md`](../cadrage/grothendieckian-lens.md), « Réconciliation avec les Epics » : le socle de Schreiber y est « au grade A côté physique, C côté conscience »). **L'isomorphisme formel n'est pas garanti** — la transitivité du grade A vers le grade C est une **hypothèse de travail**, pas un théorème.

## 4. Prédiction chiffrée falsifiable sur ICT-12c

Le substrat **ICT-12c `PregnanceAnimat`** (`MyIA.AI.Notebooks/IIT/ICT-Series/ict/pregnance_animat.py`, lignée `PregnanceAnimat`, CPU-only) porte déjà :

- Un état interne `i = (faim, baseline_pi, baseline_p_hat, position)` (cf. `ict/pregnance_animat.py` l. 80+)
- Une politique `pol : (State, i) → Action` avec coût d'inhibition (cf. `inhibited_action.py`)
- Une dissociation mesurée `s ⟂ π` (case 1 du tableau)

**Prédiction grade C** (à pré-enregistrer avant exécution, dans `docs/ict/dissociations-matrix.md` comme nouvelle case) :

> *Si l'on dote l'animat ICT-12c d'une **adjonction explicite** entre `s` (saillance perceptuelle) et `π` (valence apprise) — c'est-à-dire d'un canal `s ⇄ π` médié par une fonction `f_aj : Saillance × Prégnance → Engagement` qui est un **adjoint** au sens catégoriel (existence d'un co-adjoint vérifiant les lois d'adjonction `hom(L(x), y) ≅ hom(x, R(y))`) — alors :*
> **(P1)** *la dissociation `s ⟂ π` mesurée ICT-12c disparaît au profit d'une **corrélation contrôlée** : `corr(engagement, (s, π)) ∈ [0.5, 0.9]` médiane sur 5 seeds ;*
> **(P2)** *la dette d'inhibition (ICT-30) passe de **non-nulle** à **nulle** : la médiation adjonctive **absorbe** l'inhibition (l'agent peut désormais « décider » de coupler s et π, ce qui élimine la paralysie) ;*
> **(P3)** *la complexité algorithmique de `pol` **augmente d'au plus un facteur 2** (l'adjonction est gratuite en coût) ; toute augmentation > 5× **falsifie** la conjecture « adjonction = capacité sans coût ».*

**Null adversarial** : un animat dont `f_aj` est un **foncteur sans adjoint** (par exemple une composition libre sans co-unit) ne modifie ni (P1) ni (P2) — c'est l'**absence d'adjonction** qui tue la prédiction.

**Statut au 2026-08-30** : prédiction originale **EXÉCUTÉE ET FALSIFIÉE COMME SPÉCIFICATION** ; signature empirique plus faible du canal couplé **SUPPORTÉE**. Le protocole, les tests et les résultats reproductibles vivent dans `ict/adjonction_saillance_pregnance.py`, `ict/tests/test_adjonction_saillance_pregnance.py` et `ict/results/adjonction_saillance_pregnance_results.json`.

### 4.1 Amendement pré-exécution — observables et frontières

**Scellé avant toute exécution de la tranche.** La relecture du code révèle que les trois prédictions ci-dessus ne sont pas toutes mesurables telles quelles ; elles restent conservées comme hypothèses originales et ne sont pas réécrites après coup.

1. Dans `pregnance_animat.py`, la variable nommée `salience` vaut déjà `pi + intr`. ICT-12c mesure donc surtout `p̂ ⟂ π`, pas la dissociation `s ⟂ π`. L'exécution réutilise la batterie dédiée `salience_valence_dissociation.py`, où `s` et `π` sont tirés indépendamment, puis ajoute un canal de décision bilinéaire `σ(κs + μπ + νsπ)`.
2. Une fonction scalaire `f_aj(s, π)` n'est **pas** une adjonction catégorielle : aucune catégorie, paire de foncteurs, naturalité ou bijection de hom-sets n'est définie ici. Le traitement est nommé **canal couplé**, jamais preuve d'adjonction. Les nulls sont les canaux `s`-seul et `π`-seul.
3. La dette d'inhibition d'ICT-30 vit dans `inhibited_action.py` / `inhibited_invention.py`, pas dans ce substrat. **P2 originale est non testable dans cette tranche** ; une entropie de décision est rapportée comme diagnostic exploratoire, sans être renommée « dette d'inhibition ».
4. `corr(engagement, (s, π))` n'a pas de définition canonique. **P1 opérationnelle**, évaluée sur les graines `(0, 1, 7, 42, 99)`, exige dans au moins 4/5 graines : `|ρ(dec, π | s)| ≥ 0,40` et `|ρ(dec, s | π)| ≥ 0,40` pour le canal couplé, tandis que chaque null doit laisser son canal absent sous `0,20`. Aucune bande ne sera recalibrée après mesure.
5. **P3 opérationnelle** compte les opérations scalaires ajoutées avant la sigmoïde commune : ratio `≤ 2` confirmé, `> 5` falsifié, intervalle `(2, 5]` explicitement **INCONCLUSIF**. L'ordre asymptotique reste `O(n)` dans tous les bras.

Le verdict global distingue donc deux niveaux : (a) **conjecture originale telle que spécifiée**, falsifiée si elle exige une vraie adjonction ou l'annulation de la dette ICT-30 ; (b) **signature empirique du canal couplé**, supportée seulement si P1 passe sur au moins 4/5 graines. Ce découpage empêche un succès du jouet de valider rétroactivement la thèse catégorielle.

### 4.2 Verdict post-exécution — cinq graines, seuils inchangés

L'exécution sur les graines `(0, 1, 7, 42, 99)` donne :

| Porte pré-enregistrée | Passage |
|---|---:|
| Canal couplé : les deux corrélations partielles ≥ 0,40 | **5/5** |
| Null `s`-seul : canal `π` absent ≤ 0,20 et canal `s` présent ≥ 0,40 | **5/5** |
| Null `π`-seul : canal `s` absent ≤ 0,20 et canal `π` présent ≥ 0,40 | **4/5** |
| P3 : ratio d'opérations scalaires ≤ 2 | **5/5**, ratio = **2,0** |

Les médianes du traitement sont `|ρ(dec, π | s)| = 0,9803` et `|ρ(dec, s | π)| = 0,7948`. La graine 99 du null `π`-seul dépasse le plafond de canal absent (`0,2704 > 0,20`) ; elle est conservée comme échec, sans exclusion ni recalibrage. L'ordre asymptotique demeure `O(n)`.

- **Verdict de la spécification originale : `FALSIFIED_SPECIFICATION`.** Le traitement n'instancie aucune adjonction catégorielle et P2 n'est pas mesurable sur ce substrat.
- **Verdict du canal empirique : `SUPPORTED_OPERATIONAL_CHANNEL`.** Le traitement répond aux deux canaux et les nulls mono-canal discriminent l'effet dans au moins 4/5 graines.
- **P2 : `NOT_TESTABLE_ON_THIS_SUBSTRATE`.** L'entropie de décision archivée est exploratoire ; elle ne mesure pas la dette d'inhibition ICT-30.
- **Adjonction catégorielle : `NOT_ESTABLISHED`.** Les résultats ne valident ni les hom-sets, ni la naturalité, ni la transposition Schreiber ↔ ICT.

Le JSON committé est vérifié contre une ré-exécution fraîche par le test automatisé, avec égalité exacte des champs discrets et tolérance numérique `1e-12` sur les flottants.

### 4.3 Bras Elasticité — premier bras de la triade de substrats (#8182)

§ 5(c) pose le manque décisif : *« la conjecture adjonction = capacité cognitive est **invérifiable** sur un seul substrat : une **triade de substrats** serait nécessaire pour discriminer "adjonction" de "simple augmentation de capacité" »*. Ce paragraphe exécute le **premier bras** de cette triade — le bras **Elasticité** (`Re ⊣ ℑ ⊣ &` de Schreiber, qui nomme l'inhibition) — en portant la porte **P2**, celle que la tranche ICT-12c avait déclarée `NOT_TESTABLE_ON_THIS_SUBSTRATE`.

**Substrat** : l'anneau inhibé de `ict/inhibited_action.py` (ICT-30) — 9 états, actions `{-1, 0, +1}`, **contrôlabilité** `α` qui règle l'anneau (`0.0` = inhibition totale, `1.0` = contrôle). **Variable d'intérêt** : la décision d'agir.

**Six bras**, qui ne diffèrent que par la **porte** qui autorise l'action ; la direction de l'action est identique pour tous (gloutonne vers l'état cible), de sorte que toute différence d'efficacité ou de rigidité vient de la porte seule :

| Bras | Porte | Rôle |
|---|---|---|
| `baseline` | agit ssi la contrôlabilité estimée `ĉ ≥ 0.3` | la politique du substrat (elle se replie sur le no-op sous inhibition) |
| `coupled` | `p = σ(κs + μπ + νsπ)` | le canal couplé d'ICT-12c, sur le substrat qui porte la dette |
| `additive` | `p = σ(κs + μπ)` | les deux canaux, sans interaction |
| `null_s` | `p = σ(κs)` | le canal `π` est absent |
| `null_pi` | `p = σ(μπ)` | le canal `s` est absent |
| `const` | `p = 0.5` | **contrôle advers** : aucun canal, la seule capacité d'agir |

Le bras `const` est le pivot de l'expérience : il demande si l'absorption de la dette tient au **canal** ou à la seule **capacité** d'agir.

**Portes scellées avant exécution** (aucune bande recalibrée après mesure) : `G1` le couplé répond aux deux canaux (`|ρ| ≥ 0.40` dans les deux sens) ; `G2`/`G3` chaque null exclut son canal absent (`≤ 0.20`) tout en conservant le présent (`≥ 0.40`) ; `G4` `const` ne porte **aucune** signature (les deux `≤ 0.20`) ; `G5`/`G6` le couplé — puis `const` — absorbent la rigidification (marge `0.10` nat) ; `G7`/`G8` le couplé — puis `const` — absorbent la chute d'efficacité (marge `0.05`) ; `G9` le bras additif porte lui aussi la signature ; `G10` ratio d'opérations scalaires `≤ 2`.

**Mesure de la décision** : le **taux par stimulus**, comme dans ICT-12c (chaque stimulus présenté 40 fois, taux de décision agrégé par stimulus, corrélations partielles sur ces 160 taux). *Un premier essai de ce même protocole, avec une décision binaire **par pas**, a été écarté* : le bruit d'un tirage de Bernoulli unique atténue la corrélation d'un facteur `√(p(1−p))` et efface la signature (`|ρ(dec, s | π)| = 0.198` contre `0.686` pour le taux agrégé). C'est une décision d'**estimation**, pas de seuil : les portes et les bandes ci-dessus sont celles scellées, inchangées.

**Résultats** (graines `(0, 1, 7, 42, 99)`, médianes) :

| Porte | Passage | Mesure |
|---|---:|---|
| `G1` couplé répond aux deux canaux | **5/5** | `ρ(π\|s) = +0.957`, `ρ(s\|π) = +0.631` |
| `G2` null `s` exclut `π` | **5/5** | `ρ(π\|s) = −0.009`, `ρ(s\|π) = +0.823` |
| `G3` null `π` exclut `s` | **5/5** | `ρ(s\|π) = +0.019`, `ρ(π\|s) = +0.957` |
| `G4` `const` sans signature | **5/5** | `ρ(π\|s) = +0.014`, `ρ(s\|π) = +0.106` |
| `G5` couplé absorbe la rigidification | **5/5** | `H(α=0) = 1.080` contre `0.112` pour le baseline |
| `G6` **la seule capacité absorbe aussi** | **5/5** | `H(α=0) = 0.996` pour `const` |
| `G7` couplé absorbe la chute d'efficacité | **0/5** | chute `0.668` contre `0.669` pour le baseline |
| `G8` **la seule capacité absorbe aussi** | **0/5** | chute `0.667` pour `const` |
| `G9` l'additif porte la signature | **5/5** | `ρ(π\|s) = +0.938`, `ρ(s\|π) = +0.757` |
| `G10` ratio d'opérations ≤ 2 | **5/5** | ratio `2.0` |

**Verdicts** (deux niveaux, jamais de requalification) :

- **Signature opérationnelle : `SUPPORTED_OPERATIONAL_CHANNEL`.** Le canal couplé répond aux deux canaux, les nulls mono-canal discriminent l'effet, et le bras `const` ne porte **aucune** signature — l'instrument distingue donc bien l'information du canal d'une simple quantité d'action.
- **Lecture de la rigidification : `ABSORBED_BY_CAPACITY_ALONE`.** Le couplé maintient la diversité d'actions sous inhibition totale (`H = 1.080` contre `0.112` pour le baseline qui se replie sur le no-op) — **mais le bras `const`, sans aucun canal, fait aussi bien** (`H = 0.996`). L'absorption de la rigidification est donc un effet de **quantité d'action**, pas d'**information de canal**.
- **Lecture de l'efficacité : `NOT_ABSORBED`.** Sous inhibition totale, l'environnement **ignore** les actions : la fraction de pas dans la cible vaut `0.331` pour *tous* les bras (la dérive seule déplace l'état), et `1.000` pour tous sous contrôle. La chute d'efficacité est donc **saturée** et **structurellement** incapable de distinguer les bras — la moitié « But » de P2 n'est pas une quantité absorbable par un canal sur ce substrat. Seule la moitié « rigidification » l'est, et `G6` montre qu'elle ne l'est pas *par le canal*.
- **Spécification originale de P2 : `FALSIFIED_SPECIFICATION`.**
- **Coût P3 : `SUPPORTED`** (ratio `2.0`). **Adjonction catégorielle : `NOT_ESTABLISHED`.**

Ce que ce bras **ajoute** à la conjecture : il produit un **contrôle négatif qui fonctionne**. La signature est spécifique (G1-G4 tiennent, `const` ne la porte pas), donc l'absorption observée n'est pas imputable au canal — elle l'est à la seule activité. C'est exactement la discrimination que § 5(c) exigeait, et elle tranche **contre** l'hypothèse « l'adjonction se distingue d'une simple augmentation de capacité » **sur ce bras**.

Le protocole, les tests et le résultat reproductible vivent dans `ict/adjonction_triade_elasticite.py`, `ict/tests/test_adjonction_triade_elasticite.py` et `ict/results/adjonction_triade_elasticite_results.json` ; le JSON committé est vérifié contre une ré-exécution fraîche par le test automatisé (égalité exacte des champs discrets, tolérance `1e-12` sur les flottants).

— myia-po-2026:CoursIA-3, c.771, bras Elasticité de la triade
### 4.4 Bras Cohésion — deuxième bras de la triade de substrats (#8182)

Le premier bras (§ 4.3) a tranché **contre** l'hypothèse : l'absorption de la dette y était un effet de **quantité d'action**, pas d'information de canal — le contrôle advers `const`, qui ne porte aucune signature, absorbait aussi bien. Le deuxième bras repose la **même question** sur un substrat **morphogénétique**, où la capacité que la conjecture nomme est la **localité** — la « forme » qui se ramasse depuis le diffus (`∮ ⊣ ♭ ⊣ ♯`).

**Substrat** : la réaction-diffusion de Gray-Scott (`ict/reaction_diffusion.py`) — grille `64 × 64`, `Du = 0.16`, `Dv = 0.08`. Le régime **vivant** est `F = 0.030`, `k = 0.062` : après `2400` pas, la variance du champ `V` vaut `0.01251` et l'autocorrélation spatiale `+0.92`. *Le régime par défaut de l'organe (`F = 0.0367`, `k = 0.0649`) est mort sur cette grille* — variance nulle après `9600` pas ; il a été écarté au calage, et le régime retenu est celui qui porte un motif de Turing.

**La blessure** : l'ablation de `ict/agency.py` (`U = 1`, `V = 0` dans un disque) ouvre deux plaies, de rayon `10` et `12`. Le substrat seul **ne referme pas** la plaie : sa récupération (`recovery_score` de l'organe d'agence) reste à `0.674` (grande plaie) et `0.332` (petite).

**Deux expériences, pas une.** Ce bras a été rejoué après une première version qui disait tout à partir du champ, et le champ s'est révélé **structurellement inidentifiable** : sur ce substrat, « déficit de forme » (`s`) et « proximité de forme » (`π`) sont **le même opérateur** (pas de forme à portée ⇒ région plate ⇒ `s ≈ 1`), si bien que les corrélations partielles lues sur le champ ne sont pas estimables — le null `π` y vaut `ρ(s | π) = 0.232` quelle que soit la force du couplage, et seules `3` sites sur `120` ont `π = 0`. Les deux canaux sont donc **indépendants par construction** dans la batterie de signature (tirages uniformes séparés, `|corr(s, π)| < 0.05` sur `4000` tirages), et l'expérience de réparation se joue sur le champ réel. **Ce découpage est une décision de mesure, annoncée avant exécution** : la signature mesure le *canal* (l'organe), la réparation mesure l'*effet* (le substrat) ; les deux ne sont jamais fusionnés en une corrélation unique.

**Six bras**, qui ne diffèrent que par la **porte** qui choisit où poser l'amorce de guérison :

| Bras | Porte | Nucléation effective (mesurée, 9 graines) | Rôle |
|---|---|---|---|
| `substrate` | **aucune action** | 0/9 (par construction) | le substrat seul (sa cicatrisation spontanée) : la référence des lectures de dette |
| `coupled` | `p = σ(κs + μπ + νsπ)` | **9/9** | le canal couplé d'ICT-12c, appliqué au champ |
| `additive` | `p = σ(κs + μπ)` | 8/9 | les deux canaux, sans interaction |
| `null_s` | `p = σ(κs)` | **9/9** | le canal `π` est absent |
| `null_pi` | `p = σ(μπ)` | 8/9 | le canal `s` est absent |
| `const` | `p = 0.5` | **6/9** | **contrôle advers** : aucun canal ; l'amorce part d'une cellule du champ tirée au hasard |

**Budget nominal et budget effectif ne coïncident pas.** Le budget **nominal** est le même d'un bras à l'autre — un site, une dose — mais la porte du contrôle advers vaut `0.5` (constante) : sa nucléation est donc un tirage de pile ou face, là où la porte du couplé est **saturée** (~1) au site de son propre maximum. Mesuré : le couplé et le null `s` nucléent sur `9/9` graines, l'additif et le null `π` sur `8/9`, le contrôle advers sur **`6/9`** seulement (graines `0`, `99` et `400` sans nucléation). Sur ces trois graines, la réparation du contrôle est **exactement** celle du substrat seul (écart nul au dernier chiffre). La phrase « même capacité d'agir » serait donc fausse au sens fort : elle est vraie du **budget nominal**, pas du **budget effectif**. C'est ce qui rend la lecture causale exigeante — et c'est pourquoi elle est reprise plus bas, à **budget égal**.

**Budget et dose de l'amorce, scellés au calage** : une **seule** germination par essai (le validateur de configuration refuse `n_nucleations ≠ 1` ; au calage, la germination multiple annulait la récolte), et une dose de `0.15` sur un disque de rayon `3`. **La dose a été recalibrée de `0.30` à `0.15`, et c'est le seul paramètre recalibré après une mesure** : à `0.30`, le contrôle **aveugle** progresse (`0.634` → `0.673` contre `0.578` pour le substrat seul) tandis que le couplé **recule** (`1.077` → `1.034`) — surdoser la catalyse n'aide que la main aveugle et resserre l'écart entre le canal et l'aveugle. Le recalage a eu lieu au **calage**, avant le scellement des portes : aucun seuil de porte n'a été touché, et la dose retenue est celle du protocole publié.

**Portes scellées avant exécution** (aucune bande recalibrée après mesure) : `G1` le couplé répond aux deux canaux (`|ρ| ≥ 0.40` dans les deux sens) ; `G2`/`G3` chaque null exclut son canal absent (`≤ 0.20`) tout en conservant le présent (`≥ 0.40`) ; `G4` `const` ne porte **aucune** signature (les deux `≤ 0.20`) ; `G5`/`G6` le couplé — puis `const` — absorbant la dette de réparation (marge `0.15`) ; `G7`/`G8` le couplé — puis `const` — absorbant la dette collatérale (marge `0.02`, juste au-dessus de la dérive propre du substrat entre régimes, mesurée à `1.5 %`) ; `G9` le bras additif porte lui aussi la signature ; `G10` ratio d'opérations scalaires `≤ 2`.

**Résultats** (graines `(0, 1, 7, 42, 99, 100, 200, 300, 400)`, médianes) :

| Porte | Passage | Mesure |
|---|---:|---|
| `G1` couplé répond aux deux canaux | **9/9** | `ρ(π\|s) = +0.806`, `ρ(s\|π) = +0.792` |
| `G2` null `s` exclut `π` | **9/9** | `ρ(π\|s) = +0.008`, `ρ(s\|π) = +0.859` |
| `G3` null `π` exclut `s` | **8/9** | `ρ(π\|s) = +0.858`, `ρ(s\|π) = −0.012` |
| `G4` `const` sans signature | **9/9** | `ρ(π\|s) = −0.034`, `ρ(s\|π) = +0.046` |
| `G5` couplé absorbe la dette de réparation | **9/9** | récupération `1.175` contre `0.674` pour le substrat seul |
| `G6` **la seule capacité absorbe aussi** | **0/9** | `const` : `0.674` — égal au substrat **en médiane seulement** ; par graine l'écart va jusqu'à `+0.0876` (graine `100`) et `+0.0556` (graine `1`), et il est nul sur les trois graines sans nucléation |
| `G7` couplé absorbe la dette collatérale | **3/9** | excès **médian** `+0.0153` contre `−0.0064` pour le substrat ; **médiane des écarts par graine `+0.0224`** (la porte compare par graine), **différence des médianes `+0.0217`**, pour une marge de `0.02` |
| `G8` **la seule capacité absorbe aussi** | **5/9** | `const` : excès médian `+0.0043` contre `−0.0064`, soit **différence des médianes `+0.0107`** (médiane des écarts par graine `+0.0118`), pour une marge de `0.02` |
| `G9` l'additif porte la signature | **9/9** | `ρ(π\|s) = +0.749`, `ρ(s\|π) = +0.756` |
| `G10` ratio d'opérations ≤ 2 | **9/9** | ratio `2.0` |

La graine `200` échoue `G3` (`ρ(s | π) = +0.213 > 0.20`) : elle est conservée comme échec, sans exclusion ni recalibrage.

**Le mécanisme, lisible dans les positions.** L'amorce n'est pas tirée au hasard : la porte place le couplé, l'additif et le null `s` **au même point, `(22, 32)`, à distance `10.0` du centre** — la lèvre de la plaie, dans toutes les graines — parce que le déficit de forme est maximal dans la région plate du bord. Le null `π` part à l'opposé (coin du champ, distance `41`–`45`), là où il n'y a aucune forme à portée, et le `const` part dans une cellule quelconque (`14`–`37`). **La cicatrisation suit donc l'information, pas la main** : le couplé guérit là où l'aveugle ne guérit pas.

**Verdicts** (deux niveaux, jamais de requalification) :

- **Signature opérationnelle : `SUPPORTED_OPERATIONAL_CHANNEL`.** Le canal couplé répond aux deux canaux, les nulls mono-canal discriminent l'effet, et le bras `const` ne porte **aucune** signature.
- **Lecture de la réparation : `ABSORBED_BY_THE_CHANNEL`.** Le couplé guérit (`1.175` contre `0.674`), et le contrôle advers `const` ne guérit **pas** (aucune graine ne franchit la marge `0.15`). Contrairement au bras Elasticité, l'absorption ici **n'est pas** imputable à la seule quantité d'action. **Réserve à budget égal** : le contrôle `const` nuclée moins souvent que le couplé (`6/9` contre `9/9`), sa porte valant `0.5` — l'écart de résultat ne serait donc pas imputable au canal s'il venait de ce budget. Le rejeu du contrôle **à nucléation forcée** (`p = 1`, une amorce à chaque graine) est **rapporté par un tiers** : Hermes, review de PR #29263 du 2026-11-29 (commentaire `6101380650`) — il donne `G6` à **1/9** contre `0/9` pour le contrôle tel que mesuré ici, et le verdict **tient à budget égal**. Ce rejeu n'est pas produit par cet organe : le JSON committé reste celui de la configuration d'origine.
- **Lecture du collatéral : `NOT_ABSORBED`.** Ni le canal (`3/9`) ni la seule capacité (`5/9`) n'atteignent la majorité de `6/9`. **Cette lecture est marginale et le reste** : sur la grande plaie, l'écart mesuré ne dépasse la marge (`0.02`) que de `0.0024` (médiane des écarts par graine `+0.0224` ; différence des médianes `+0.0217`), et la dérive propre du substrat entre deux régimes vaut `1.5 %`. Le collatéral n'est donc **pas** absorbé, mais l'écart est de l'ordre du bruit de mesure ; sur la petite plaie, l'écart du couplé **tombe sous la marge dans les trois lectures** — excès médian du couplé `+0.0155` contre `+0.0046` pour le substrat, soit **différence des médianes `+0.0110`**, **médiane des écarts par graine `+0.0087`**, moyenne des écarts `+0.0089`.
- **Spécification originale de la triade : `FALSIFIED_SPECIFICATION`.** **Coût : `SUPPORTED`** (ratio `2.0`). **Adjonction catégorielle : `NOT_ESTABLISHED`.**

**Ce que ce bras ajoute à la conjecture** : il produit le **contrepoint** du bras Elasticité. Là-bas, l'absorption était un effet de quantité d'action ; ici, elle est un effet d'**information de canal** — le contrôle advers n'a aucun canal et ne guérit pas. Mais le gain est **limité** : le null `s` (un seul canal) guérit **aussi bien** que le couplé (`1.175` contre `1.175`, même placement). Ce n'est donc **pas l'interaction** entre les deux canaux qui produit l'effet, mais le seul fait que le placement soit **informé** ; et la porte `null_pi` échoue parce que, près de la plaie, la forme est absente par construction. La triade tranche donc en faveur de la **forme faible** de l'hypothèse (« un canal n'est pas une simple augmentation de capacité ») et **contre** sa forme forte (« l'adjonction vient de l'interaction des canaux ») — ce qui reste cohérent avec `NOT_ESTABLISHED` sur le plan catégoriel.

Le protocole, les tests et le résultat reproductible vivent dans `ict/adjonction_triade_cohesion_reparation.py`, `ict/tests/test_adjonction_triade_cohesion_reparation.py` et `ict/results/adjonction_triade_cohesion_reparation_results.json` ; le JSON committé est vérifié contre une ré-exécution fraîche par le test automatisé (égalité exacte des champs discrets, tolérance `1e-12` sur les flottants).


### 4.5 Bras Solidité — troisième et dernier bras de la triade de substrats (#8182)

> Ce § 4.5 (bras Solidité) est livré par la PR #29387 ; le § 4.4 (bras Cohésion) par la PR #29263. L'ordre final des sections est 4.3 → 4.4 → 4.5.

Le premier bras (§ 4.3) a tranché **contre** l'hypothèse, le deuxième (§ 4.4) a produit son contrepoint. Le troisième repose la **même question** sur le seul substrat de la triade qui porte la porte de Schreiber elle-même : l'**obstruction**, c'est-à-dire ce qui empêche le recollement — le `S⊥` du prototype (§ 2.3). La question n'est plus « l'action fait-elle quelque chose ? » mais « **une action locale annule-t-elle l'obstruction ?** ».

**Substrat** : les sections de proxys d'ICT-15d — trajectoire Gray-Scott (`F = 0.030`, `k = 0.062`, grille `64 × 64`, `800` pas) quantilée en `4` symboles, découpée en `30` fenêtres, et trois proxys par fenêtre (`spectral_gap`, `sens_mean`, `sens_max`). L'obstruction est celle de l'organe `ict/cech_obstruction.py` (mesure #7744) : le **cocycle** de Čech, c'est-à-dire la part du désaccord entre proxys que les relations affines par paires n'absorbent pas. Le substrat porte la porte : sur les neuf graines, `mean_cocycle ∈ [0.560, 0.616]`, `sign_consistency ∈ {0.633, 0.667}`, `obstruction_ratio ∈ [1.78, 2.09]`, et le verdict de classe est `NON_TRIVIAL` sur les neuf.

**Le témoin d'identification** : la série locale d'holonomie `h = r_AB + r_BC − r_AC` reproduit **exactement** le cocycle de l'organe (RMS identique, écart `0.0` sur les neuf graines) ; le test automatisé le vérifie. Sans ce contrôle, la mesure locale ne serait pas celle de l'organe.

**Témoin négatif** : le census ICT-15d mesure quatre substrats ; `axelrod` (replicateur) porte une classe **TRIVIALE** (cocycle `0.0`, verdict `TRIVIAL`). Il est reporté comme témoin : la mesure sait lire zéro, l'obstruction n'apparaît pas par artefact de mesure.

**Deux expériences, pas une** : la *signature* mesure l'opérateur de canal sur une batterie synthétique aux attributs indépendants ; l'*effet* mesure le cocycle réel du substrat. Les deux ne sont jamais fusionnés en une corrélation unique — même discipline que § 4.4.

**Six bras**, qui font **la même action** — un déplacement local de norme L2 `dose` dans l'espace des sections normalisées, orienté contre le défaut cyclique local — et ne diffèrent que par le **choix de la fenêtre** touchée :

| Bras | Fenêtre touchée | Rôle |
|---|---|---|
| `substrate` | aucune | le substrat intact : la référence des lectures de dette |
| `coupled` | `argmax(κs̃ + μπ̃ + νs̃π̃)` | le canal couplé d'ICT-12c, appliqué au substrat |
| `additive` | `argmax(κs̃ + μπ̃)` | les deux canaux, sans interaction |
| `null_s` | `argmax(μπ̃)` | le canal `s` est absent |
| `null_pi` | `argmax(κs̃)` | le canal `π` est absent |
| `const` | **tirée au hasard** | **contrôle advers** : la capacité seule, sans canal |

Les canaux sont lus sur le substrat : `s(w) = |h(w)|` (défaut cyclique local) et `π(w)` (excès local de cobord, moyenne des trois résidus de transport en valeur absolue) ; ils sont standardisés avant pondération, pour que `κ`, `μ` et `ν` aient le même sens quel que soit le substrat.

**Le `argmax` est départagé de façon déterministe.** Le champ Gray-Scott se stabilise sur quelques régimes : quatre à cinq fenêtres partagent le score maximal à 1 ulp près. Sur ces ex aequo, le premier indice renvoyé par `np.argmax` dépend de l'ordre de sommation de la plateforme — le même protocole choisirait une fenêtre différente sur une autre version de numpy, et le résultat committé cesserait d'être reproductible. On retient donc le **plus petit indice** du groupe des fenêtres à moins de `1e-9` du maximum : ce groupe est **identique** sous `numpy 1.26.4` et `numpy 2.x` (mesuré sur les neuf graines, étendue intra-groupe ≤ `8,9e-16`), donc le choix aussi.

**La dose est la même pour tous les bras** : `0.20` en unités de section. Le déplacement **appliqué** est borné par le défaut local de la fenêtre visée (corriger plus que le défaut n'aurait pas de sens) : il vaut `0.200` pour le bras couplé sur les neuf graines, et de `0.021` à `0.200` (médiane `0.107`) pour le contrôle adverse. **Le canal ne coûte donc aucune action supplémentaire** : il change le *placement*, pas la quantité.

**Portes scellées avant exécution** : `G1` le couplé répond aux deux canaux (`|ρ| ≥ 0.40` dans les deux sens) ; `G2`/`G3` chaque null exclut son canal absent (`≤ 0.20`) tout en conservant le présent (`≥ 0.40`) ; `G4` `const` ne porte **aucune** signature (les deux `≤ 0.20`) ; `G5`/`G6` le couplé — puis `const` — absorbent le **défaut local** (marge `0.01` sur la chute du cocycle) ; `G7`/`G8` le couplé — puis `const` — **trivialisent la classe** d'obstruction (le verdict de classe passe à `TRIVIAL`) ; `G9` le bras additif porte lui aussi la signature ; `G10` ratio d'opérations scalaires `≤ 2`.

**Résultats** (graines `(0, 1, 7, 42, 99, 100, 200, 300, 400)`, médianes) :

| Porte | Passage | Mesure |
|---|---:|---|
| `G1` couplé répond aux deux canaux | **9/9** | `ρ(π\|s) = +0.806`, `ρ(s\|π) = +0.792` |
| `G2` null `s` exclut `π` | **9/9** | `ρ(π\|s) = +0.008`, `ρ(s\|π) = +0.859` |
| `G3` null `π` exclut `s` | **8/9** | `ρ(π\|s) = +0.858`, `ρ(s\|π) = −0.012` |
| `G4` `const` sans signature | **9/9** | `ρ(π\|s) = −0.034`, `ρ(s\|π) = +0.046` |
| `G5` couplé absorbe le défaut local | **9/9** | cocycle `0.5614 → 0.5227` (chute médiane `0.0386`) |
| `G6` **la seule capacité absorbe aussi** | **2/9** | `const` : cocycle `0.5614 → 0.5598` (chute médiane `0.0017`) |
| `G7` couplé trivialise la classe | **0/9** | verdict `NON_TRIVIAL → NON_TRIVIAL` sur les neuf |
| `G8` **la seule capacité trivialise aussi** | **0/9** | idem |
| `G9` l'additif porte la signature | **9/9** | `ρ(π\|s) = +0.749`, `ρ(s\|π) = +0.756` |
| `G10` ratio d'opérations ≤ 2 | **9/9** | ratio `2.0` |

**Les deux `G6` ne sont pas un effet : ce sont deux tirages.** Sur les graines `42` et `400`, la fenêtre tirée au hasard par le contrôle porte un **défaut maximal** — la même valeur de défaut que la fenêtre que le canal choisit (`42` : une autre fenêtre du groupe ex aequo ; `400` : la fenêtre même). Le champ `const_window_at_max_defect` le rapporte. Le champ Gray-Scott se stabilise sur quelques régimes : **quatre à cinq** fenêtres portent le défaut maximal sur chacune des neuf graines, soit une probabilité de coïncidence de `13 %` à `17 %` par graine (moyenne `14,8 %`), **≈ `1,3`** coïncidence attendue sur les neuf graines et `P(≥ 2) ≈ 39 %`. Les deux `G6` sont donc **compatibles avec le hasard**, et la majorité de `7/9` reste non franchie.

**La comparaison n'est pas faussée par la quantité d'action.** Le contrôle adverse applique *moins* de déplacement que le couplé (médiane `0.107` contre `0.200`), parce que la fenêtre qu'il tombe porte un défaut plus petit. Une comparaison en valeurs absolues mêlerait donc le placement et la quantité d'action. L'**efficacité** — effet par unité de déplacement appliqué — tranche : `0.193` pour le couplé contre `0.016` pour le contrôle, soit un rapport de **12.2**. L'écart d'effet ne s'explique donc pas par la quantité d'action faite.

**Verdicts** (deux niveaux, jamais de requalification) :

- **Signature opérationnelle : `SUPPORTED_OPERATIONAL_CHANNEL`.** Le canal couplé répond aux deux canaux, les nulls mono-canal discriminent l'effet, et le bras `const` ne porte **aucune** signature.
- **Lecture du défaut local : `ABSORBED_BY_THE_CHANNEL`.** Le couplé fait tomber le cocycle sur les neuf graines (`G5` : `9/9`), le contrôle adverse sur deux (`G6` : `2/9`, et les deux sont des coïncidences de tirage). Contrairement au bras Elasticité, l'absorption n'est **pas** imputable à la seule quantité d'action : à quantité égale, l'effet suit l'information.
- **Lecture de la classe : `NOT_ABSORBED`.** Ni le canal (`G7` : `0/9`) ni la seule capacité (`G8` : `0/9`) ne trivialisent la classe d'obstruction : après l'action, le verdict reste `NON_TRIVIAL` sur les neuf graines. **L'obstruction survit à l'action locale.**
- **Spécification originale de la triade : `FALSIFIED_SPECIFICATION`.** **Coût : `SUPPORTED`** (ratio `2.0`). **Adjonction catégorielle : `NOT_ESTABLISHED`.**

**Ce que ce bras ajoute à la conjecture.** Deux choses, de sens opposé.

1. *Du côté du canal* : comme § 4.4, l'effet suit l'information et non la quantité d'action — mais le gain reste **marginal** : le null `π` (canal `π` absent, placement sur le seul défaut cyclique) atteint le **même** effet que le couplé sur les neuf graines (`0.0384` contre `0.0386`), et le null `s` l'atteint sur sept. C'est donc l'information qui agit, pas l'interaction entre les deux canaux — même verdict que § 4.4, sur un autre substrat.
2. *Du côté de la porte* : c'est le premier bras où la porte **résiste**. L'action locale, même bien placée, fait tomber le cocycle de `0.039` en médiane — et la classe reste `NON_TRIVIAL` sur les neuf graines : **l'obstruction ne se trivialise pas**. La Solidité de Schreiber se lit ici dans son sens strict : l'obstruction cohomologique n'est pas une dette qu'une action locale absorberait ; elle en déplace le poids sans l'annuler (le coboundaire, lui, baisse de `0.007` : le déplacement rend la structure un peu plus recollable, sans la rendre recollable).

C'est la raison pour laquelle la spécification de la triade est `FALSIFIED_SPECIFICATION` sur ce bras, alors même que la porte du canal est franchie : **la conjecture « l'adjonction se distingue d'une simple augmentation de capacité » reçoit un soutien du côté du canal et un refus du côté de la porte.**

Le protocole, les tests et le résultat reproductible vivent dans `ict/adjonction_triade_solidite.py`, `ict/tests/test_adjonction_triade_solidite.py` et `ict/results/adjonction_triade_solidite_results.json` ; le JSON committé est vérifié contre une ré-exécution fraîche par le test automatisé (égalité exacte des champs discrets, tolérance `1e-12` sur les flottants).

**Une limite, et ce que le bras mesure malgré elle.** Le substrat de ce bras est ICT-15d, et c'est précisément le terrain qu'**ICT-15k** reprend pour en faire la critique : « le résultat antérieur `TRIVIAL` provenait d'une cochaîne pondérée qui ne construisait ni le nerf ni la condition de cocycle » (`../../MyIA.AI.Notebooks/IIT/ICT-Series/ICT-11-Capstone-PhiFK/ICT-15k-RecollementMacroCells-Python.ipynb`, « Question et hypothèses »), et son § 4 le redit : « le 15d du strand mesurait une cochaine sans nerf ; ici on oublie la bande frontière ». La critique porte : le cocycle de Čech lu ici n'est pas l'obstruction d'un recouvrement **imposé par le substrat**, c'est une cochaine posée sur des sections que l'expérimentateur a choisies.

Ce que le bras mesure malgré elle est **le cocycle de l'organe sur ces sections**, et rien de plus large. Le témoin d'identification — la série d'holonomie locale reproduit le cocycle de `ict/cech_obstruction.py` à l'écart `0.0` — attache la lecture à l'organe, donc le verdict `NOT_ABSORBED` vaut pour ce que l'organe mesure sur ICT-15d ; il ne dit pas que « l'obstruction » en général résiste, et encore moins qu'aucun substrat ne la porterait ailleurs. La transposition de la même question à l'obstruction **native** de 15k n'est pas un réglage du protocole : elle est mesurée séparément, dans `ict/measure_15k_native.py` et `ict/results/ict15k_native_aggregate.json` (neuf graines ; moteur transcrit du carnet et vérifié contre ses sorties committées par `ict/tests/test_recollement_15k.py`). Sur cette obstruction native, l'action locale absorbe le défaut local (résidu nul sur les macrocells amendées, `9/9` graines) mais ne retire, en médiane, que **`0,81 %`** de l'obstruction à la dose `1` (oracle), et **aucune** dose inférieure à `256` ne trivialise la classe (`0/9` à `1`, `8`, `32`, `64` et `128`) : la fermeture exige d'amender tout le support (`256` ouverts ; `9/9` graines trivialisées à la dose `256`).

C'est la même **forme** de verdict que ce § 4.5, sur un substrat où la critique de 15k ne s'applique pas — mais ce n'est pas le même objet, et la mesure ne s'y substitue pas : les deux obstructions sont distinctes (cocycle statique de sections d'un côté, défaut dynamique de recollement de l'autre), l'action et la dose y sont des constructions de mesure, et le placement de l'action y est un **oracle** (aucun canal 15k sans vérité n'a été construit, le canal du bras y est aveugle). L'organe de Čech du bras est de surcroît **dégénéré** sur l'alphabet booléen des macrocells de 15k (`h ≡ 0`) : les portes `G5`–`G8` n'y ont pas de sens, et la mesure 15k n'est donc pas un second point du même graphe. Le présent bras reste un point unique, honnêtement étiqueté : son verdict porte sur la cochaine de l'organe lue sur les sections d'ICT-15d, et un substrat qui porterait un cocycle **non dégénéré** sur un recouvrement imposé reste le quatrième substrat ouvert de § 7(e).

— myia-po-2026:CoursIA-3, c.771, bras Solidité de la triade (PR #29387)

## 5. Honnêteté grade C

- **(a)** La transposition Schreiber ↔ ICT est une **lecture** du substrat ICT à travers le vocabulaire modal de Schreiber, pas une validation de la thèse « la physique catégorielle est l'articulation du réel ». Schreiber est grade A (SUGRA dérivée) ; ICT reste grade C documentaire.
- **(b)** Les adjonctions proposées (Forgetful ⊣ Free sur S1→S2, S3→S4, Global sections ⊣ Const sur S⊥) sont des **candidates plausibles** : elles rendent la conjecture non-vide, mais leur caractère « minimal » ou « canonique » n'est pas démontré. D'autres adjonctions candidates (par exemple `Tensor ⊣ Hom`, `Left adjoint ⊣ Right adjoint` au sens de Day/Kan) pourraient également capturer la transition S_k → S_{k+1}.
- **(c)** Le test chiffré § 4 utilise ICT-12c comme substrat — un choix **arbitraire** parmi ~30 substrats ICT candidats. La conjecture « adjonction = capacité cognitive » est **invérifiable** sur un seul substrat : une **triade de substrats** (S1+S2+S3 ou S2+S3+S4 ou S⊥+S2+S5) serait nécessaire pour discriminer « adjonction » de « simple augmentation de capacité ». **Les trois bras sont désormais exécutés — § 4.3 (Elasticité, sur ICT-30), § 4.4 (Cohésion, sur la réaction-diffusion de Gray-Scott ; PR #29263) et § 4.5 (Solidité, sur les sections de Čech d'ICT-15d) : la triade est complète.** Les trois discriminations fonctionnent, et elles ne concluent pas de la même façon : le bras Elasticité tranche **contre** l'hypothèse (l'absorption de la dette d'inhibition est un effet de **quantité d'action**, pas d'information de canal — le contrôle advers `const` absorbe aussi bien, sans porter de signature), le bras Cohésion tranche **pour** la forme faible (à quantité égale, l'effet suit l'information : le contrôle adverse ne guérit pas), et le bras Solidité montre que **la porte résiste** — l'obstruction ne se trivialise pas sous l'action locale, même bien placée. Aucun des trois bras ne livre d'adjonction catégorielle.
- **(d)** La conjecture forte § 3 (« les trois triplets de Schreiber **sont** les adjonctions ») est **disproportionnée** à la base grade C documentaire. À étiqueter explicitement comme **spéculative**, jamais à présenter au-dessus de son grade.
- **(e)** Aucune **preuve formelle** (Lean, Coq) n'est fournie — Schreiber lui-même travaille en homotopie type theory au grade A, ICT n'a pas (encore) cette capacité. La formalisation Lean d'ICT en adjoint est un **chantier à part** (cf. `grothendieck_lean/` lake, qui porte déjà les concepts `SheafCohomology` au grade A ; l'extension aux adjonctions Cohesion/Elasticity/Solidity est faisable mais non livrée).

## 6. Crédit témoin & sources

- **Schreiber, U.** « Perì Pantheōrías », *nLab*, 2025-03-08 (notes pour *Theories of Everything with Curt Jaimungal*). Vérifié firsthand : la page **ne parle pas** de conscience (cf. [#8182](https://github.com/jsboige/CoursIA/issues/8182) § « Précaution cardinale »). L'importation est donc **structurelle** (vocabulaire modal), pas thématique.
- **ICT strates** : cadrage `docs/cadrage/grothendieckian-lens.md` § « deux axes » + `docs/ict/dissociations-matrix.md` (matrice 4-objets `(s, q, π, W)`).
- **Cohomologie Čech** : `../../MyIA.AI.Notebooks/IIT/ICT-Series/ICT-11-Capstone-PhiFK/ICT-15d-CechObstruction-Python.ipynb` + `dissociations-matrix.md` § ICT-15d-corr.
- **Adjonction Forgetful ⊣ Free** : forme catégorielle classique (Mac Lane, *Categories for the Working Mathematician*, Springer 1998, ISBN 978-0387984032). Grade A (mathématique), importation grade C.
- **Tresse** : [#7738](https://github.com/jsboige/CoursIA/issues/7738) CLOSED — la cartographie Thom/Grothendieck/Schmidhuber/Friston est posée.
- **Iceberg** : [#8182](https://github.com/jsboige/CoursIA/issues/8182) § « La carte des insights » — aucun des trois triplets de Schreiber n'était listé en L1-L5 (Schreiber est L0, hors-iceberg) ; l'apport de ce prototype est de **refermer** la boucle Schreiber ↔ tresse en proposant un mapping catégorie-par-catégorie.

## 7. Suite (hors scope PR)

- **(a)** Pré-enregistrement chiffré ICT-12c § 4 à pousser dans `docs/ict/dissociations-matrix.md` (case supplémentaire, gated sur pré-enregistrement — pas une livraison immédiate). **Idem pour le bras Elasticité § 4.3** : ses portes et bandes scellées (`G1`–`G10`) sont le pré-enregistrement à pousser comme case supplémentaire de la matrice. **Idem pour les bras Cohésion § 4.4 et Solidité § 4.5** : leurs portes et bandes scellées (`G1`–`G10` ; marges de réparation `0.15` et de collatéral `0.02` pour le bras Cohésion) sont, eux aussi, le pré-enregistrement à pousser comme case supplémentaire de la matrice.
- **(b)** Test d'exécution : créer `MyIA.AI.Notebooks/IIT/ICT-Series/ict/adjonction_saillance_pregnance.py` (canal `f_aj` adjoint + 5 seeds + verdict honnête). **Une PR séparée** (chantier exécution), ce prototype ne fait que poser la conjecture. *Fait* (PR #13580), et prolongé par le bras Elasticité § 4.3.
- **(c)** Formalisation Lean des adjonctions S1→S2 et S3→S4 (chantier `grothendieck_lean/` à étendre). Faisable mais demande un lake grade A — pas une livraison de ce cycle.
- **(d)** Discussion sur l'invariant catégoriel minimal : Forgetful ⊣ Free, Tensor ⊣ Hom, ou une adjonction non-standard ? Hors scope, à débattre en `tresse-cartographie.md` si la case § 4 livre `CONFIRMED` ou `PARTIEL`. **Le bras § 4.3 ne livre ni l'un ni l'autre** (`FALSIFIED_SPECIFICATION` au niveau P2, `NOT_ESTABLISHED` au niveau catégoriel) : la discussion sur l'invariant minimal reste ouverte. **Les trois bras de la triade sont désormais exécutés (§ 4.3, § 4.4, § 4.5) et aucun ne livre d'invariant minimal** : les trois renvoient `FALSIFIED_SPECIFICATION` au niveau de la spécification et `NOT_ESTABLISHED` au niveau catégoriel.
- **(e)** ~~Exécuter les deux bras restants de la triade — **Cohésion** (localité, morphogenèse) et **Solidité** (obstruction au recollement) — sur des substrats qui portent leurs portes.~~ **Fait** : le bras **Cohésion** (PR #29263) et le bras **Solidité** (§ 4.5) sont exécutés sur des substrats qui portent leurs portes. La triade de § 5(c) est donc **complète**, et le verdict « la seule capacité absorbe » (bras Elasticité) est **généralisé** plutôt qu'établi sur un seul bras : il ne vaut que sur ce bras — les deux autres montrent que l'effet suit l'information (Cohésion) et que la porte résiste (Solidité). **Suite** : la question a été reposée sur l'obstruction **native** d'ICT-15k, et la mesure est versée sous `ict/measure_15k_native.py` et `ict/results/ict15k_native_aggregate.json` (détail et limites au dernier paragraphe de § 4.5) : l'action locale y absorbe le défaut local sans retirer que `0,81 %` de l'obstruction, et la classe ne se trivialise qu'en amendant tout le support — même forme de verdict que § 4.5, sur un autre objet, et **sans** l'organe de Čech, dégénéré sur cet alphabet. Ce qui reste ouvert est donc nommé : un quatrième substrat, portant la même question sur une autre famille **et** instrumentant un cocycle non dégénéré sur un recouvrement imposé par le substrat.

## 8. Index

- **Issue de veille** : [#8182](https://github.com/jsboige/CoursIA/issues/8182) — jalon 3 (conjecture strates = adjonctions).
- **Tresse conceptuelle** : [#7738](https://github.com/jsboige/CoursIA/issues/7738) — CLOSED, cadrage livré.
- **Substrat-test proposé** : ICT-12c `PregnanceAnimat` (`MyIA.AI.Notebooks/IIT/ICT-Series/ict/pregnance_animat.py`).
- **Matrice de dissociation** : `docs/ict/dissociations-matrix.md` (la case « s ⟂ π » est déjà testée).
- **Lens grothendieckienne** : [`docs/cadrage/grothendieckian-lens.md`](../cadrage/grothendieckian-lens.md), sections « Quand le recollement échoue — que mesure le désaccord ? » et « Réconciliation avec les Epics » (où Schreiber est cité en une ligne).

