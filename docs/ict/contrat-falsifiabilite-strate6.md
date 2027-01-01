> REFERENCE — vivante — dernière révision 2026-12-30

# Contrat de falsifiabilité de la thèse unificatrice — strate 6

> **Objet.** Ce document est la **promotion en doc durable** du contrat de falsifiabilité de la
> strate 6, jusqu'ici porté par le fil de l'issue [#7291](https://github.com/jsboige/CoursIA/issues/7291).
> Il ne crée aucun contrat : il **consigne** ce qui a été écrit dans ce fil, mot pour mot quand
> la formulation est normée (prédictions, bandes, verdicts), et **cite** la source de chaque
> affirmation.
>
> **Portée.** Le document **enregistre** un état qui reste ouvert. Il **ne prend aucune
> décision** de clôture, de levée de gel, ni d'arbitrage stratégique : la barrière de
> clôture de #7291 est une **décision ai-01 / user**, décrite en § 8 et laissée telle quelle.
>
> **Source unique.** Tout ce qui suit provient du fil de #7291, lu en entier.
> Les seules vérifications hors fil portent sur l'**existence des chemins cités** et sur
> l'**état actuel des artefacts déjà mergés**, signalées comme telles.

## 0. Repères

| Repère | Valeur |
|---|---|
| Issue source | [#7291](https://github.com/jsboige/CoursIA/issues/7291) — « contrat de falsifiabilité », ouverte |
| Epic | #4588 |
| Jambes gating | #7287 (ICT-18b, budget de réversibilité) et #7289 (substrat argumentation) |
| Instruments mergés | `ict/reversibility_budget.py` (PR #7334), `ict/argumentation.py` (PR #7336, phase A ; #7341, phase B) |
| Spec du capstone | [DELIVERED] po-2027, 06/09 — commentaire `c.5559274024` |
| Statut du présent document | consolidation de fil, **aucune décision** |

## 1. La thèse unificatrice

> **« L'altérité est-elle un budget ? »**

La question falsifiable, telle qu'écrite dans la spec :

> la destruction d'altérité agentique (mesurée clause 1) entraîne-t-elle un effondrement du
> budget de réversibilité B (ICT-18b) — avec la signature temporelle du contre-régime
> (clause 3) — sur deux substrats indépendants (clause 2) ?

La thèse **ne gagne le droit d'être écrite dans la série que si le verdict tombe tel quel,
y compris négatif ou dissocié**. Cette clause de publication est reprise telle quelle dans
les deux pré-enregistrements de jalon (§ 5).

## 2. Les quatre clauses

### Clause 1 — Mesure d'altérité : diversité des points de consigne intrinsèques (ICT-9)

Arbitrage des candidats fait dans la spec :

| Candidat | Verdict | Raison |
|---|---|---|
| **(a) Diversité des points de consigne (ICT-9)** | **PRIMAIRE** | Seul candidat définissable **sans changement d'espace** sur les deux substrats : le point de consigne est l'`anchor` de `state_space_budget` (substrat adoption, dynamique continue) **et** l'état absorbant de la TPM discursive (substrat argumentation, `state_signature` base-3). Mesure d'altérité et budget vivent dans le même espace — condition pour que la corrélation clause 2 soit *testable* et non décorative. |
| (c) Bassins attracteurs occupés (ICT-8) | **SECONDAIRE** (validation croisée) | Version coarse-grained de (a) : deux ancres dans un même bassin ne comptent pas double. Dérivable de (a) (ancre par politique → bassin par ancre) ; sert de contrôle que la diversité d'ancres n'est pas un artefact de maille. |
| (b) Info mutuelle entre politiques | **ÉCARTÉE comme primaire** | Exige des politiques sur un espace d'états commun observable : vrai sur la TPM discursive (encodage signature), faux sur l'adoption où les politiques vivent dans des espaces hétérogènes — MI non comparable inter-substrats. |
| (d) Labellings soutenables | **CONTRÔLE substrat S2 uniquement** | N'existe que sur l'AF de Dung (`grounded_labeling` et sémantiques complètes) — substrat-spécifique par construction. Collier de (a) sur le substrat argumentation. |

**Définition opérationnelle.** A(Σ) = nombre effectif de points de consigne distincts =
`exp(H(p_ancres))`, où `p_ancres` est la distribution des ancres par boule de consigne (boules
de rayon `consigne_radius` disjoints). A = 1 : monoculture parfaite. A = k : diversité
maximale.

**Instruments clause 1.**
- Substrat S1 : `ict.reversibility_budget.state_space_budget` / `budget_curve`.
- Substrat S2 : `ict.argumentation.belief_transition_matrix` + états absorbants de la TPM.

**Limites documentées (exigées par la clause).**

1. Sensible au choix de `consigne_radius` → un scan de rayon accompagne chaque mesure (le
   budget lui-même expose `budget_curve` pour cela).
2. Ne capte pas la diversité d'algorithme au sein d'un même point de consigne : deux politiques
   *différentes* qui visent *le même* état valent A = 1. C'est voulu — c'est exactement le
   levier du contre-régime (clause 3 : la coordination forcée converge les ancres **et**
   robustit court terme).
3. `exp(H)` suppose des bassins identifiables ; si les ancres ne se partitionnent pas en
   boules disjointes → `RefusDeMesure` (patron #13837 : refus distingué du zéro), jamais un
   arrondi silencieux.

### Clause 2 — Substrats : destruction d'altérité et budget mesurés INDÉPENDAMENT

**S1 — adoption / monoculture** (banc contrôlé, gabarit des bancs strate 7
`ict/collective_adoption.py` #7746) : N agents, k politiques distinctes (k = 1 : monoculture ;
k ∈ {2, 4, 8} : collaboration), **même budget total de rencontres**. Altérité manipulée
exogènement par k. Budget : `state_space_budget` / `budget_curve` sur l'état agrégé,
perturbations dans la boule de rayon r, retour dans la région de consigne en ≤ τ pas.

**S2 — chambre d'écho argumentative** (`ict/argumentation.py`) : un même DungAF (candidats
canoniques : `nixon_diamond`, `controversial_chain`, + AF généré), ordres d'arrivée
contrastés — écho (le même camp revient, attaques concentrées → convergence vers un labeling
unique) vs débat (ordres mixtes). Altérité manipulée par la concentration de l'ordre. TPM du
débat : `belief_transition_matrix(af, order, encoding="signature")`. Budget :
**`work_budget_normalized(P, pi)`** — le budget travail est défini sur TPM, donc mesuré par
un instrument *différent* de celui de S1 : l'indépendance clause 2 porte sur la paire
(substrat, instrument de budget). σ du régime : `discourse_irreversibility(P)`.

**S3 — arrays chimériques (ICT-4)** : OPTION, non bloquant — mixage intra-système des
politiques (le chemin intermédiaire entre monoculture et pleine collaboration), pertinent si
J1/J2 rendent un verdict dissocié.

**La corrélation est TESTÉE, pas illustrée.** Par substrat, A est *manipulée* (pas seulement
observée) et B mesurée ; τ de Kendall A↔B + pente, intervalles par bootstrap sur **≥ 20 seeds
par bras** (leçon #14890 : 5 seeds ne tranchent pas un miss). Rapporter le compte de seeds
où chaque verdict tient, pas seulement la médiane.

### Clause 3 — Contre-régime : la signature temporelle pré-enregistrée

Le régime avoué : la coordination FORCÉE (k = 1, ordre écho) **augmente** le budget à court
terme. La thèse doit le traverser, pas l'esquiver.

- **Court terme (r < r\*)** : B_MONO(r) ≥ B_COOP(r) prédit — la monoculture robustit tant
  qu'elle tient.
- **Queue (r ≥ r\*)** : r\* (rayon où B franchit 0,5) plus petit en MONO ; temps de retour
  médian à τ fixé plus long en MONO (**queue lourde**) ; effondrement abrupt et différé vs
  dégradation graduelle — mesuré par la pente de `budget_curve` par régime.
- **σ** : `discourse_irreversibility` prédit σ_MONO > σ_COOP (bascules à sens unique quand la
  monoculture cède) sur S2 ; analogue entropique sur S1.
- **EWS** : `covariation_with_ews` — la co-variation budget↔early-warning prédite plus
  lisible en MONO (pli unique net) que COOP (dégradation douce). Si elle est lisible partout,
  la signature EWS est non-discriminante : le publier tel quel.

**Le test n'est pas « COOP > MONO »** (faux à court terme) **mais la combinaison « MONO ≥ COOP
sous r\* ET MONO < COOP au-delà »** — la deuxième dérivée temporelle du budget. Un capstone
qui ne mesure que la région r < r\* vaut `CHANGES_REQUESTED` (clause 3 du contrat).

### Clause 4 — Pré-enregistrement (patron #14880, durci par la leçon #14890)

Avant **CHAQUE** run : commentaire pré-reg avec (i) hypothèses falsifiables H1..Hn et
**bandes prédites** (pas juste des directions), (ii) arbre de décision à issues fermées,
(iii) gate P0 = reproduction d'un run historique de chaque instrument à 1e-6 avant toute
mesure neuve.

## 3. Verdicts nommés

Verdicts fermés, par substrat puis agrégé (extraits de la spec) :

| Verdict | Définition |
|---|---|
| `ALTÉRITÉ_BUDGET_RÉELLE` | corrélation A↔B tenue (bootstrap 20 seeds) ET signature contre-régime conforme |
| `ALTÉRITÉ_BUDGET_NULLE` | indistinguable à puissance suffisante |
| `INVERSION` | MONO domine partout, queue comprise (la thèse est réfutée par son contre-régime : dénouement légitime, à publier tel quel) |
| `NON_DISCRIMINANT` | signatures confondues, la mesure clause 1 ne sépare pas les régimes |
| `REFUS_DE_MESURE` | ancres non partitionnables / TPM dégénérée (≠ zéro, #13837) |

**Dissociations publiées telles quelles** : si S1 et S2 rendent des verdicts opposés, les deux
paraissent et l'agrégation le dit — jamais de moyenne qui maquille.

> **Note de forme sur le nommage.** La spec écrit les verdicts accentués
> (`ALTÉRITÉ_BUDGET_RÉELLE`, `ALTÉRITÉ_BUDGET_NULLE`). Le code et les artefacts du banc J1
> utilisent la forme ASCII `ALTERITE_BUDGET_NULLE` (constaté dans
> `MyIA.AI.Notebooks/IIT/ICT-Series/ict/strate6_s1_adoption.py` et
> `scripts/results/strate6_s1_aggregate.json`, hors fil). Les deux formes désignent le même
> verdict ; le fil conserve la forme accentuée.

## 4. Les instruments

Les deux bancs **réutilisent les organes existants**, sans réimplémentation :

| Substrat | Modules | Rôle |
|---|---|---|
| S1 (adoption) | `ict/reversibility_budget.py` (`state_space_budget`, `budget_curve`) + `ict/collective_adoption.py` (banc strate 7 #7746) | mesure d'altérité A(Σ) et budget B |
| S2 (chambre d'écho) | `ict/argumentation.py` (`belief_transition_matrix`, `discourse_irreversibility`, `state_signature`, `belief_trajectory`) + `ict/reversibility_budget.py` (`work_budget_normalized`, `covariation_with_ews`) | TPM, budget travail, σ |

Le refus de mesure est porté par `RefusDeMesure` (patron #13837), réutilisé tel quel.

## 5. Les pré-enregistrements

### 5.1 Pré-reg J1 — substrat S1 « adoption polyconvictionnelle »

Posé **avant tout run J1** (claim po-2027 ; commentaire `c.6007595872`, 06/10). Aucune mesure
S1 n'avait été exécutée à l'heure du commentaire. Les seules connaissances préalables
utilisées pour les bandes sont **documentées et committées** : docstrings
d'`ict/collective_adoption.py` (rho_c, cascade), sémantique d'`ict/reversibility_budget.py`
(B = fraction de retours dans la boule de consigne en ≤ τ pas), outputs committés
ICT-18b/ICT-28.

**Banc (décisions fixées).**

- Extension d'`AdoptionGame` (sous-classe dans un module neuf
  `ict/strate6_s1_adoption.py`, noyau Roth-Erev et appariement repris tels quels,
  `_softmax`/`mutual_information` importés de `ict.signaling_convention`).
- `n_states = 4` (alphabet de conventions fixe : 8 bijections C1..C8 choisies une fois pour
  toutes par tirage seedé `rng(0)`, C1 = identité — mêmes 8 pour tous les bras).
- `N = 48` : 32 agents **épinglés** (`instigator_strength = 10`, n'apprennent pas) répartis à
  parts égales entre les k conventions actives du bras (k ∈ {1, 2, 4, 8} → 32/16/8/4 par
  convention), + 16 **flotteurs** naïfs (Roth-Erev, Q uniforme).
- **Entraînement** : T_train = 4000 tours (`train`, `anneal_to = 0.1`), température 0,5.
  « Même budget total de rencontres » : identique pour les 4 bras (mêmes tours, même
  appariement uniforme sur toute la population).
- **État agrégé** x(t) ∈ simplexe de dimension 8 : fraction des 48 agents dont la convention
  dominante ≈ C_j. Dimension **fixe inter-bras**.
- **Ancre (consigne)** : `anchor = x(T_train)`. A(Σ) primaire = `exp(H(anchor))` ; secondaire
  (c) = nombre de conventions d'anchor de masse ≥ 0,05 (bassins).
- **Perturbation** (boule de rayon r, L2 sur le simplexe) : redistribution des engagements —
  synthèse seedée des Q-tables réalisant x′ dans la boule, **épinglés inclus**. Granularité
  1/48 ≈ 0,021 → grille r ∈ {0,05 ; 0,10 ; 0,15 ; 0,25 ; 0,35 ; 0,50}.
- `step_fn` : avancer W = 50 tours depuis la configuration réalisée ; **τ = 15 fenêtres**
  (750 tours). `consigne_radius = 0,10` (L2 autour de `anchor`), avec **scan documenté**
  {0,05 ; 0,10 ; 0,20} (limite 1 de la clause 1).
- **Puissance** : 20 seeds/bras (seeds 0..19), 4 bras, `n_samples = 40` perturbations/rayon/seed.
  Comptes par seed publiés pour chaque hypothèse, jamais la médiane seule. Bootstrap 10k sur
  les seeds pour IC 95 % des médianes et pentes.

**Hypothèses falsifiables J1 (bandes prédites).**

| # | Prédiction | Bande |
|---|---|---|
| **H1** (court terme) | B_MONO(0,05) ≥ B_COOP8(0,05) — la monoculture robustit tant qu'elle tient | B_MONO(0,05) ∈ [0,90 ; 1,00] ; ΔB = B_MONO − B_COOP8 (médiane seeds) ∈ [0,02 ; 0,25] |
| **H2** (r\*) | r\* plus petit en MONO ; r\* = premier rayon où B médian < 0,50 (jamais → r\* := >0,60) | r\*_MONO ∈ [0,15 ; 0,45] ; r\*_COOP8 ∈ [0,30 ; >0,60] ; séparation r\*_COOP8 − r\*_MONO ≥ 0,10 |
| **H3** (queue lourde) | effondrement abrupt vs dégradation graduelle : pente \|ΔB/Δr\| sur [r\*, r\*+0,15] | pente_MONO ≥ 1,5 × pente_COOP8 |
| **H4** (corrélation A↔B) | τ de Kendall (A(Σ) médian, r\* médian) sur les 4 bras — plus d'altérité, queue plus longue | **après amendement (§ 5.3)** : τ ∈ {+1/3 ; +1} ; réfuté par {−1/3 ; −1} |
| **H5** (manipulation) | A(Σ) monotone en k — la manipulation d'altérité est valide | A(1) = 1,00 ; A(2) ∈ [1,5 ; 2,0] ; A(4) ∈ [2,8 ; 4,0] ; A(8) ∈ [4,5 ; 8,0] |

**Arbre de décision fermé J1.**

1. **P0 échoue** → `REFUS_DE_MESURE` (instrument) — arrêt, réparer avant toute mesure (≠ zéro, #13837).
2. **H5 hors bandes** → `NON_DISCRIMINANT` — la mesure clause 1 ne sépare pas les régimes ;
   arrêt, pas de verdict thèse.
3. H5 OK →
   - **H1 ∧ H2 ∧ H3 dans bandes ∧ H4 = τ conforme** → `ALTÉRITÉ_BUDGET_RÉELLE` (S1).
   - **H2 inversé (r\*_MONO ≥ r\*_COOP8) ∧ H3 inversé** → `INVERSION` — la coordination forcée
     domine partout, queue comprise : réfutation par contre-régime, à publier telle quelle.
   - **H1 non conforme (ΔB ≤ 0) ∧ H2 ∧ H3 non conformes** → `ALTÉRITÉ_BUDGET_NULLE` —
     indistinguable à puissance suffisante.
   - **Tout autre mixte** → dissociation **publiée par hypothèse** (comptes seeds par H),
     verdict agrégé S1 = celui de la signature contre-régime (H1-H3), H4 rapporté séparément.
     Jamais de moyenne qui maquille.

**Gate P0 J1 (avant toute mesure neuve, à 1e-6).**

- **P0.a** : `pytest` vert au SHA de tête sur `ict/tests/`, `ICT-Series/tests/`.
- **P0.b** : reproduction seedée de la `budget_curve` committée dans les outputs **ICT-18b**.
- **P0.c** : reproduction seedée d'un run `AdoptionGame.train` des outputs **ICT-28**.

### 5.2 Pré-reg J2 — substrat S2 « chambre d'écho argumentative »

Posé **avant tout run J2** (claim `c.6301559575`, pré-reg `c.6301591797`). Aucune mesure S2
n'avait été exécutée à l'heure du commentaire. Connaissances préalables : docstrings
d'`ict/argumentation.py` (Phase A : `belief_transition_matrix`, `discourse_irreversibility`,
états absorbants, « σ ~ 0 sur un débat déterministe à ordre fixe » ; Phase B : bascules à sens
unique) et `ict/reversibility_budget.py` (`work_budget_normalized`, `covariation_with_ews`),
plus le verdict J1 S1 (`ALTERITE_BUDGET_NULLE`, #19486) — dont la lecture informe les bandes
d'écart de ce pré-reg (elles sont fixées **avant** d'ouvrir une seule trajectoire S2).

**Banc (décisions fixées).**

- Module neuf `ict/strate6_s2_echo.py` : noyau repris tel quel — `belief_trajectory`,
  `state_signature`, `belief_transition_matrix`, `discourse_irreversibility` importés
  d'`ict.argumentation` ; `work_budget_normalized`, `covariation_with_ews` importés
  d'`ict.reversibility_budget` ; `RefusDeMesure` réutilisé.
- **AF** : `controversial_chain(n = 12)` — le seul canonique non dégénéré pour l'ordre
  (Nixon/Tweety sont trop courts : chaîne de 2-3 arguments = TPM à ~3 états, pas de mesure de
  queue). n = 12 < la borne d'énumération 15 de `preferred_extensions` (contrôle clause 1(d)
  licite).
- **Manipulation de l'altérité A** (exogène, par la concentration de l'ordre) : un ordre est
  une permutation des 12 arguments **bio-typée par camp** (pair = camp A, impair = camp B, et
  0 attaque 1 → les attaques sont inter-camps). Loi de mélange dirigée par un paramètre
  **c ∈ {0.0, 0.25, 0.50, 0.75, 1.0}** : avec probabilité 1 − c on pioche l'argument le plus à
  gauche non encore arrivé du camp majoritaire restant (comportement **écho**), avec probabilité
  c on alterne de camp (**débat**). c = 0 = écho pur ; c = 1 = débat parfait.
  `effective_alterity` = entropie du profil de camp de la séquence → A(c) monotone en c (H5).
- **Puissance** : **20 seeds/bras** (seeds 0..19), 5 bras, **M = 40 ordres** par (bras, seed).
  Comptes par seed publiés ; bootstrap 10k sur les seeds pour IC 95 % des médianes et pentes.

**Mesures (une par trajectoire, aux organes existants).**

- **TPM** : `belief_transition_matrix(af, order, encoding="signature")` (préserve l'identité
  des arguments — requis par la clause 1 pour que A et B vivent dans le même espace).
- **B = `work_budget_normalized(P, pi)`** (budget travail, instrument S2 — DISTINCT de
  `state_space_budget` de S1 : c'est la définition clause 2 de l'indépendance).
- **σ = `discourse_irreversibility(P)["sigma"]`**.
- **Contrôle clause 1(d)** : nombre de `preferred_extensions(af)` (identique pour tous les
  ordres d'un même AF).

**Hypothèses falsifiables J2 (bandes prédites).**

| # | Prédiction | Bande |
|---|---|---|
| **H1** | σ_ECHO > σ_DEBAT — la concentration de l'ordre produit des bascules à sens unique | médiane σ(c = 0) ∈ [0.05, 0.80] nats ; médiane σ(c = 1) ∈ [0.00, 0.05] nats ; Δσ = σ_ECHO − σ_DEBAT > 0 |
| **H2** | B_ECHO < B_DEBAT — le débat porte plus de budget-travail normalisé | médiane B(c = 1) − médiane B(c = 0) ∈ [0.005, 0.30] |
| **H3** (corrélation A↔B) | τ de Kendall (A médian, B médian) sur les 5 bras **> 0** — plus d'altérité, plus de budget | τ ∈ {+2/5 ; +3/5 ; +4/5 ; +1} ; τ ≤ −1/5 = réfuté |
| **H4** (EWS) | `covariation_with_ews` : `contract_valid` vrai en ECHO (pli net) ; si vrai partout → non-discriminant, à publier tel quel | ECHO : tau_budget_vs_ews ≤ −0.5, p < 0.05 ; si DEBAT aussi → clause « non-discriminant » |
| **H5** (manipulation) | A monotone en c — la manipulation d'altérité est valide | A(0) = 1,00 ; A monotone croissante ; A(1) ∈ [1.8, 2.6] (5 bras, deux camps équilibrés) |

**Arbre de décision fermé J2.**

1. **P0 échoue** → `REFUS_DE_MESURE` (instrument) — arrêt, réparer avant toute mesure (≠ zéro, #13837).
2. **H5 hors bandes** → `NON_DISCRIMINANT` — la mesure clause 1 ne sépare pas les régimes ;
   arrêt, pas de verdict thèse.
3. H5 OK →
   - **H1 ∧ H2 ∧ H3 dans bandes ∧ H4 conforme** → `ALTÉRITÉ_BUDGET_RÉELLE` (S2).
   - **H1 ∧ H2 inversés** (σ_ECHO ≤ σ_DEBAT ∧ B_ECHO ≥ B_DEBAT) → `INVERSION` — l'écho porte
     la réversibilité partout : réfutation, à publier telle quelle.
   - **H1 ∧ H2 non conformes** (Δσ ≈ 0 ∧ ΔB ≈ 0 à puissance suffisante) →
     `ALTÉRITÉ_BUDGET_NULLE` (S2) — indistinguable, à rapporter tel quel (cohérent avec le
     verdict J1 S1).
   - **Tout autre mixte** → dissociation **publiée par hypothèse** (comptes seeds par H),
     verdict agrégé S2 = celui de la signature σ+B (H1-H2), H3/H4 rapportés séparément. Jamais
     de moyenne qui maquille.

**Gate P0 J2 (avant toute mesure neuve, à 1e-6).**

- **P0.a** : `pytest` vert au SHA de tête sur `ict/tests/test_argumentation.py`,
  `ict/tests/test_reversibility_budget.py`.
- **P0.b** : reproduction seedée de la `sigma` committée dans les outputs **Phase A** de
  `ict/argumentation.py` — la TPM et σ du `_phase_a_report` doivent être reproduites à 1e-6.
- **P0.c** : `preferred_extensions(controversial_chain(12))` retourne le **même nombre**
  d'extensions quel que soit l'ordre.

### 5.3 Amendement du pré-reg J1 — correction du signe de H4

Amendement posté **avant le déblindage** (commentaire `c.6010593089`). Découverte en écrivant
le script d'analyse, avant toute lecture des bras COOP : seuls k = 1 / pilote avaient été
regardés (9/80 runs MONO seulement visibles ; aucun bras COOP observé).

Le pré-reg `c.6007595872` portait une **incohérence interne** sur H4 :

- **H2** prédit r\*_MONO dans [0,15 ; 0,45] **<** r\*_COOP8 dans [0,30 ; >0,60] — soit, avec
  A(1) < A(2) < A(4) < A(8) (H5), une association **positive** entre A médian et r\* médian
  entre les bras extrêmes.
- **H4** exigeait τ(A médian, r\* médian) dans {−1 ; −1/3} — une association **négative** —
  alors que son propre gloss dit « plus d'altérité, queue plus longue », qui est une
  association positive (queue plus longue = r\* plus grand).

Les bandes H2 et le gloss H4 disent la même chose ; seul le signe de la bande H4 le contredit.
La thèse enregistrée (spec #7291, clause 3) dit bien : destruction d'altérité → effondrement
plus **précoce** du budget (r\* plus petit en MONO), temps de retour plus longs en MONO à τ
fixe (queue lourde **temporelle**, distincte de r\*). La cohérence interne force donc :

> **H4 corrigé** : τ(A médian, r\* médian) sur les 4 bras prédit dans {+1/3 ; +1} ; réfuté par
> {−1/3 ; −1}.

Concrètement : si l'altérité retarde l'effondrement (H2), τ doit être positif ; un τ négatif
dirait que plus d'altérité avance l'effondrement — ce serait une dissociation rapportée telle
quelle. Le script d'analyse (`analyze_sweep`) porte la bande corrigée + l'amendement en note
de sortie.

### 5.4 Artefacts

Règle commune aux deux pré-reg : l'agrégat falsifiable (comptes par seed, bandes, verdicts) va
dans le repo ; les séries complètes > 512 Ko vont hors repo (règle `results-artifact-policy`),
chemin cité dans le body.

## 6. État mesuré des jalons

### 6.1 J1 — substrat S1 : livré, verdict `ALTERITE_BUDGET_NULLE`

| Fait | Source |
|---|---|
| Pré-enregistrement J1 | c.6007595872, 06/10 |
| Amendement H4 (avant déblindage) | c.6010593089 |
| Livraison | PR **#19486**, MERGED **2026-10-07** (banc S1) |
| Verdict | **`ALTERITE_BUDGET_NULLE`** (S1) — « les prédictions ne tiennent pas à puissance suffisante, rapporté tel quel dans le titre et le body de #19486 » |

Implémentation de la clause 1 et de la clause 3 dans le même banc :
`MyIA.AI.Notebooks/IIT/ICT-Series/ict/strate6_s1_adoption.py` — `effective_alterity()`
(l. 356), `_r_star` (l. 563), `_slope_tail` (l. 578), `analyze_sweep` (l. 589+), bootstrap par
seed. Agrégat : `scripts/results/strate6_s1_aggregate.json` (verdict `ALTERITE_BUDGET_NULLE`),
séries complètes `scripts/results/strate6_s1_sweep.jsonl` et
`scripts/results/strate6_s1_consigne_scan.jsonl`. (Chemins vérifiés sur `main` au
2026-11-29.)

#### Note du 2026-12-27 — ce que `B` mesure (#35086)

La clause 2 et le § 5.1 décrivent `B` comme la fraction de retours dans la zone de consigne
« en ≤ τ pas ». Le banc mesure autre chose : l'**occupation finale**, c'est-à-dire la
fraction des trajectoires dont l'état est dans la zone **après exactement** τ = 15 fenêtres.
Une trajectoire qui entre dans la zone puis en sort compte comme un échec. Le texte
pré-enregistré reste tel quel ; la précision s'ajoute ici.

Les mêmes trajectoires (mêmes graines, même ordre d'appel) ont été relues avec trois
mesures. `B` recalculé est égal, ligne à ligne, au sweep et au scan de consigne publiés.

| Mesure | Question posée | Verdict de l'analyse pré-enregistrée (zone 0,10) |
|---|---|---|
| occupation finale (publiée) | dans la zone à τ ? | `ALTERITE_BUDGET_NULLE` |
| premier passage | entré au moins une fois en ≤ τ fenêtres ? | `ALTERITE_BUDGET_NULLE` |
| maintien | entré et jamais ressorti jusqu'à τ ? | `ALTERITE_BUDGET_NULLE` |

**Aucun résultat ne change** : H1 à H4 restent hors bandes (H3 non calculable), H5 reste
dans les bandes, et r\* (lu sur la courbe médiane) est identique pour les trois mesures. À la
zone 0,10, le premier
passage dépasse l'occupation finale d'au plus 0,05 sur les courbes médianes (316
trajectoires sur 19 200 entrent puis sont dehors à τ) ; le maintien et l'occupation finale
ont les mêmes médianes.

**H1, lue au rayon 0,05, mesure le maintien et non le retour.** À ce rayon, plus petit que
la zone, le point perturbé demandé est déjà dans la zone pour toutes les trajectoires, et
le premier passage vaut 1,00 pour les 20 graines en MONO comme en COOP8 (ΔB = 0, IC 95 %
[0 ; 0]) : sur le retour, H1 ne peut rien départager. Ce que l'occupation finale distingue
est le fait de rester : en moyenne sur les graines, 0,88 en MONO contre 1,00 en COOP8
(COOP8 au-dessus pour 6 graines, MONO au-dessus pour aucune). La médiane des écarts reste
nulle.

**Le seuil r\* dépend de la zone de consigne.** Les bandes pré-enregistrées ne valent qu'à
la zone 0,10.

| Zone de consigne | r\* k = 1 | r\* k = 2 | r\* k = 4 | r\* k = 8 |
|---|---|---|---|---|
| 0,05 | 0,25 | 0,10 | 0,10 | 0,10 |
| 0,10 (pré-enregistrée) | non franchi | 0,15 | 0,15 | 0,15 |
| 0,20 | non franchi | 0,35 | 0,35 | 0,35 |

Calcul : `MyIA.AI.Notebooks/IIT/ICT-Series/ict/strate6_s1_trois_mesures.py`. Données :
`scripts/results/strate6_s1_trois_mesures.jsonl` et agrégat
`scripts/results/strate6_s1_trois_mesures_aggregate.json`.

#### Note du 2026-12-30 — le seuil r\* et le dernier rayon encore au-dessus de 50 %

La convention `r\*` publie le **premier** rayon dont la mesure est strictement sous 50 %.
Sur une courbe qui n'est pas décroissante, ce seuil se lit comme un effondrement alors que la
zone est encore occupée plus loin sur la grille. Le **dernier** rayon dont la mesure n'est
pas strictement sous 50 % (noté `r+`) est donc publié **à côté** de `r\*`, pour les trois
mesures et les quatre bras.

Les deux seuils partagent la même frontière (50 %) : `r\*` la coupe par le bas, `r+` par le
haut. Ils **ne se suivent pas** quand `r+ >= r\*`, c'est-à-dire quand la courbe recoupe 50 %.

**Sur les 80 courbes du banc** (4 bras × 20 graines, zone de consigne 0,10) :

| Mesure | courbes qui recoupent 50 % | `r+` k = 1 | `r+` k = 2 | `r+` k = 4 | `r+` k = 8 |
|---|---:|---:|---:|---:|---:|
| occupation finale (publiée) | **2 / 80** | 0,50 | 0,10 | 0,10 | 0,10 |
| maintien | 2 / 80 | 0,50 | 0,10 | 0,10 | 0,10 |
| premier passage | 0 / 80 | 0,50 | 0,10 | 0,10 | 0,10 |

(`r+` médian sur les graines ; il coïncide ici avec `r+` lu sur la courbe médiane. `r\*` sur la
courbe médiane reste : non franchi en k = 1, 0,15 en k = 2, 4 et 8.)

Les deux courbes qui recoupent 50 % sont les graines **13 et 16 du bras k = 1**. La graine 13,
en entier :

| Rayon | 0,05 | 0,10 | 0,15 | 0,25 | 0,35 | 0,50 |
|---|---:|---:|---:|---:|---:|---:|
| occupation finale | 32,5 % | 75 % | **85 %** | 30 % | 15 % | 5 % |
| au moins un passage | 100 % | 100 % | 90 % | 32,5 % | 17,5 % | 7,5 % |
| maintien | 32,5 % | 75 % | 85 % | 30 % | 15 % | 5 % |

`r\*` y vaut 0,05 (premier rayon sous 50 %) et `r+` vaut 0,15 (dernier rayon où la zone est
encore occupée à 85 %) : lire `r\*` seul donnerait un effondrement immédiat alors que la zone
tient à 85 % au rayon 0,15.

**Les seuils divergent aussi entre mesures** : `r\*` (occupation finale) diffère de `r\*`
(premier passage) sur **6 / 80** courbes — 2 fois (0,05 contre 0,25) et 4 fois (0,15 contre
0,25).

**Aucun verdict ne bouge** : les trois mesures rendent toujours `ALTERITE_BUDGET_NULLE` et les
prédictions pré-enregistrées restent telles quelles. Ce qui change est la lecture du seuil
publié, qui doit se lire avec son complément.

Calcul : `MyIA.AI.Notebooks/IIT/ICT-Series/ict/strate6_s1_rayons_critiques.py` (module neuf ;
`r\*` reste celui de l'organe `analyze_sweep`, il n'est pas réimplémenté). Données :
`scripts/results/strate6_s1_trois_mesures.jsonl`. Agrégat :
`scripts/results/strate6_s1_rayons_critiques.json`.

### 6.2 J2 — substrat S2 : arrêté avant run, verdict `NON_DISCRIMINANT`

Commentaire d'arrêt posté par `myia-po-2023:CoursIA` le **2026-10-20**, **avant tout run** du
banc (claim `c.6301559575`, pré-reg `c.6301591797` ; cité par l'[OVERRIDE] comme `c.6301631556`).
La lane rend la main : la question est un **amendement de spec**, pas un choix de lane.

**Ce qui est mesuré (deux pilotes indépendants, reproductibles).**

- **Mesure 1 — `controversial_chain(n = 12)`** (arbre) : trajectoire de labelings `in/out`
  parfaite, **aucun `undec`** à aucun préfixe. Pour tout ordre σ = 7.96e-09 et B = 0.8777,
  **identiques bit-pour-bit** entre écho (c = 0), mixte (c = 0,5) et débat (c = 1), 20 seeds
  chacun.
- **Mesure 2 — AF cyclique** (2 anneaux de 4 + attaques croisées) : même verdict — σ = 5.31e-09,
  B = 0.8272, identiques sur les trois régimes.

**Cause racine (lue dans l'organe, pas conjecturée).** `belief_trajectory`
(`argumentation.py:226`) calcule à chaque pas le labeling grounded du **sous-AF induit
complet** par les arguments arrivés (`af.induced(arrived)`). Deux propriétés de la sémantique
grounded tuent la manipulation :

1. Le labeling grounded du sous-AF induit **ne dépend pas de l'ordre d'arrivée** des
   arguments — c'est le point fixe de la fonction caractéristique, une propriété du graphe.
   Toute permutation des mêmes arguments produit la **même** séquence de labelings.
2. Sur un sous-AF complet (sans argument « non encore arrivé »), l'algorithme **ne laisse jamais
   d'`undec` résiduel** sur un graphe sans cycle non résolu ; et même sur un cycle, la
   trajectoire d'états de croyance est invariante par permutation.

Donc `belief_transition_matrix(af, order)` est **invariante par permutation** : la TPM est la
même quel que soit `order`. **L'ordre d'arrivée — l'unique levier par lequel la spec manipule
l'altérité S2 — n'existe pas dans l'organe.** H5 du pré-reg (A monotone en c) est triviale à
satisfaire (l'entropie du profil de camp de la séquence est monotone), mais elle est
**découplée** de toute mesure : A varie, B et σ ne bougent pas. C'est exactement le verdict
`NON_DISCRIMINANT` (pré-reg, arbre point 2) — sauf qu'il n'est pas un résultat
expérimental, il est **structurel** : aucune mesure ne peut séparer les régimes.

**Ce que la clause 4 interdit.** La clause 4 et l'anti-workaround (SOTA) interdisent de
**construire un instrument différent** (ordre-sensible : incrémental sans ré-évaluation
globale, suspension d'`undec`, cadency) pour forcer la discrimination — ce serait mesurer un
autre objet que celui de la spec, et maquiller le résultat. La question posée est donc :
**la spec S2 est-elle amendée** pour (a) changer d'instrument de trajectoire (ordre-sensible, à
justifier comme « le même espace » clause 1), (b) changer de levier de manipulation (structure
de l'AF, pas ordre), ou (c) accepter que le substrat argumentation ne porte pas la thèse et
déplacer S2 ?

**Décision requise, non prise à ce jour.** L'amendement de la spec J2 relève du cadre
coordinateur/user, conformément à « l'exécution de J1-J3 reste à dispatcher (ai-01) ». Il
n'a pas été fait dans le fil consulté.

> **Note d'état (hors fil, vérifié sur `main` au 2026-11-29).** Le module de banc S2
> `ict/strate6_s2_echo.py` **n'existe pas** dans l'arbre : cohérent avec un arrêt avant run.

### 6.3 J3 — capstone : carnet livré, deux écarts nommés

| Fait | Source |
|---|---|
| Carnet | `MyIA.AI.Notebooks/IIT/ICT-Series/ICT-Argumentation-Capstone-Python.ipynb` |
| Livraison | PR **#23864** — `Add(ict,#23777): carnet capstone du palier 21 -- triplet, refutation de sigma, quatre lectures` — MERGED **2026-11-01** |
| Exécution | Cellules de code exécutées avec sorties (C.2) — vérifié sur `main` au 2026-11-29 |
| Contenu couvert vs liste J3 de l'[OVERRIDE] | agrégation (protocole agrégé), verdicts nommés (y compris « non résolu » sur dispersion nulle), carnet, quatre lectures + collage, témoins négatifs, exercices |
| **Écarts nommés** | « test de corrélation croisé » et « matrice de dissociation » **absents par le nom et par grep** du carnet |

Sur les deux écarts : ils venaient de la spec de conversion (06/09) ; la note de conception
#23786 (APPROVED ai-01, MERGED) **ne les contient pas non plus** dans son esquisse §7. Juger si
le design approuvé doit encore ces deux items — ou s'il les a remplacés — est une
**arbitration de spec**, pas un geste worker.

> **Note d'état (hors fil, vérifié sur `main` au 2026-11-29).** Le carnet comporte toutes ses
> cellules de code avec `execution_count` non nul et sorties non vides ; les chaînes
> « corrélation croisée » et « matrice de dissociation » y ont 0 occurrence ; « palier 20 » y
> apparaît 4 fois, « palier 21 » 0 fois. Ces quatre faits sont cohérents avec le fil.

**Point connexe, hors périmètre du contrat.** Une revue consultant du 21/10 (lane amont
`myia-ai-01:Argumentum`, lecture seule) a constaté que la ligne
`docs/ict/dissociations-matrix.md:113` attribuait à Argumentum un statut « Fortement soutenu »
sur des « 5 classes de drift Argumentum » (IN_SYNC / SRC_DRIFT / TRAD_DRIFT / MISSING_LANG /
ORPHAN_ROW) **inexistantes dans le code** — ces noms sont ceux de l'organe de synchronisation
des traductions. La correction a été livrée par la PR #23165 (4 occurrences réécrites d'après ce
que le carnet mesure réellement). Cette correction **ne touche pas** les clauses 1 à 4 du
présent contrat.

### 6.4 Historique de maturité (leçon de lecture)

Une mesure du 21/11 (`myia-po-2028:CoursIA`) avait évalué la maturité des clauses **dans les
jambes livrées de juillet** (#7334/#7336/#7341) : clause 1 NON LIVRÉE, clause 2 MOITIÉ
(deux substrats oui, corrélation non), clause 3 NON LIVRÉE, clause 4 LIVRÉE. Ces lignes sont
exactes **pour ces jambes seules** mais périmées de sept semaines lues comme l'état du
contrat : la conversion en spec a été exécutée le 06/09, la clause 1 est implémentée et
exécutée depuis le 07/10 (J1), la clause 3 dans le même banc, et le verdict J1 est publié.
Reste exact dans cette mesure : les jambes de juillet seules ne portent aucune mesure
d'altérité indépendante, et le capstone du palier 20 **ne préempte pas** le contrat strate 6
(ligne hors-contrat, exacte).

## 7. Ce qui reste à livrer

| Jalon | Contenu | Gate |
|---|---|---|
| **J1** | Pré-reg + substrat S1 (adoption, bras k ∈ {1,2,4,8}, 20 seeds/bras, budget + contre-régime + scan rayon) | pré-reg AVANT run ; gate P0 reproduction |
| **J2** | Substrat S2 (écho vs débat, budget travail + σ + labellings soutenables en contrôle) | idem |
| **J3** | Agrégation + test de corrélation croisé + verdicts nommés + mise à jour de la matrice de dissociation ICT + notebook capstone (C.2, 3 exos) | verdicts par prédiction, dissociations publiées |

J1 : **livré** (PR #19486). J2 : **arrêté avant run** (`NON_DISCRIMINANT` structurel).
J3 : **partiellement livré** par la PR #23864 (§ 6.3), avec deux écarts nommés.

## 8. La barrière de clôture — décision ai-01 / user, non prise ici

L'issue #7291 est **ouverte**. Un dossier `[CLOSURE PREFLIGHT]` (lane `myia-po-2028:CoursIA-3`,
31/10) proposait `CLOSE` au motif que l'acceptance comporte une seconde branche (« fermée
avec verdict »). Le coordinateur a tranché par **[OVERRIDE] `lane myia-ai-01:CoursIA` du
2026-10-31 : KEEP** — l'issue reste ouverte.

Motif de l'[OVERRIDE], cité : cette branche « ne vaut que si les jambes **réfutent** la thèse :
« ou fermée avec verdict si les jambes réfutent la thèse ». Aucune jambe ne l'a réfutée. C'est
la **première** branche qui a été exécutée, le 06/09 : la conversion en spec du capstone. Le
corps de #23777 (capstone strate 6, en cours à l'époque) citait d'ailleurs #7291 comme
« horizon altérité, GATED », encore ouverte ; la fermer laisserait J3 sans hôte et
contredirait l'issue sœur.

**Les deux voies de fermeture, fixées par l'[OVERRIDE] du 31/10 :**

- **Voie 1** — « J3 livré suffit », **ou** un **delta nommé** (le « test de corrélation
  croisé » + la « matrice de dissociation », dus, ou remplacés par le design approuvé #23786).
  Si le delta est jugé dû : grain worker MED/notebook-python.
- **Voie 2** — un **verdict écrit** qui tranche que le `NON_DISCRIMINANT` de J2 **réfute la
  clause 2** telle qu'opérationnalisée : c'est le dénouement « fermée avec verdict » prévu par
  l'acceptance. Ce verdict-là **reste à écrire ; il ne se présume pas**.

Un troisième point est **hors du présent document** mais gêne la lecture du carnet : la
**contradiction « palier 20 / palier 21 »**. Deux notes de conception de `main` se contredisent,
et aucune n'a cédé :

| Source sur `main` | Ce qu'elle prescrit |
|---|---|
| `docs/ict/banc-strate7-note-de-conception.md` §« Position dans la carte » | **Inverser** : palier 20 = strate 6 (argumentation), 21 = strate 7. Mais la note **subordonne** : « *si la note #23777 la confirme*, l'inversion 20/21 est tranchée pour la série » |
| `docs/ict/palier21-argumentation-note-de-conception.md` (note sœur #23777, approuvée ai-01) | « **Le capstone devient la tête du palier 21** » — la confirmation attendue **n'est pas donnée** |
| Carnet capstone, 4 occurrences | `palier 20` |
| `COURSE_CATALOG.generated.json` + `CURRICULUM.generated.ttl` | « capstone du palier **20** » (artefacts d'automatisation) |

Le carnet porte donc le numéro que la note de l'**autre** série prescrivait **conditionnellement**,
et sa propre note de conception dit l'inverse. Un fix markdown-only 20 → 21 contredirait la
note de strate 7 (dont la condition n'est pas remplie) ; laisser 20 contredit la note de la
série. Les deux gestes sont des régressions de cohérence : **il n'y a pas de fix worker
possible, seulement un arbitrage.** Le catalogue généré ne se met pas à jour à la main. Cet
arbitrage revient à ai-01 ; une fois la phrase écrite dans le fil, le fix du carnet et la
régénération du catalogue deviennent un grain LIGHT mécanique.

> **Ce document ne prend aucune de ces décisions.** Il enregistre l'état de la barrière ; la
> lever — voie 1 ou voie 2, arbitrage 20/21, amendement de spec S2 — est une **décision
> ai-01 / user**. Tant qu'elle n'est pas prise, l'issue reste ouverte et le présent document
> reste un constat.

## 9. Références croisées

| Cible | Nature |
|---|---|
| [#7291](https://github.com/jsboige/CoursIA/issues/7291) | issue source — contrat de falsifiabilité (ouverte) |
| `docs/ict/dissociations-matrix.md` | matrice de dissociation ICT (J3 devait la mettre à jour) |
| `docs/ict/palier21-argumentation-note-de-conception.md` | note de conception sœur #23777 (APPROVED ai-01) — source de la contradiction 20/21 |
| `docs/ict/banc-strate7-note-de-conception.md` | note sœur de strate 7 — conditionne l'inversion 20/21 |
| `MyIA.AI.Notebooks/IIT/ICT-Series/ICT-Argumentation-Capstone-Python.ipynb` | carnet capstone (PR #23864) |
| `MyIA.AI.Notebooks/IIT/ICT-Series/ict/strate6_s1_adoption.py` | banc J1 (PR #19486) |
| `MyIA.AI.Notebooks/IIT/ICT-Series/ict/reversibility_budget.py` | organe budget (PR #7334) |
| `MyIA.AI.Notebooks/IIT/ICT-Series/ict/argumentation.py` | organe argumentation (PR #7336 / #7341) |
| `MyIA.AI.Notebooks/IIT/ICT-Series/ict/collective_adoption.py` | gabarit de banc adoption (strate 7, #7746) |
| `scripts/results/strate6_s1_aggregate.json` | agrégat falsifiable J1 (verdict `ALTERITE_BUDGET_NULLE`) |
| #4588 | Epic parent |

### Commentaires cités

| Identifiant | Nature |
|---|---|
| `c.5559274024` | [DELIVERED] Spec du capstone strate 6 — po-2027, 06/09 (conversion en spec) |
| `c.5559310981` | Commentaire de spec également cité comme tel par l'[OVERRIDE] du 31/10 et par la revue consultant Argumentum du 21/10 (voir § 10, ambiguïté 1) |
| `c.6007595872` | Pré-enregistrement J1 (06/10) |
| `c.6010593089` | Amendement du pré-reg J1 — correction du signe de H4, avant déblindage |
| `c.6301559575` | [CLAIMED] J2 (po-2023) |
| `c.6301591797` | Pré-enregistrement J2 |
| `c.6301631556` | Commentaire d'arrêt J2 — `NON_DISCRIMINANT` structurel (20/10), cité par l'[OVERRIDE] |
| `c.6549284764` | [CLOSURE PREFLIGHT] CLOSE (po-2028:CoursIA-3, 31/10) — rejeté par l'[OVERRIDE] |
| `[OVERRIDE]` 31/10 | Décision coordinateur `myia-ai-01:CoursIA` : **KEEP**, issue ouverte |

## 10. Ambiguïtés de la source — conservées, non tranchées

1. **Deux identifiants pour la spec de conversion.** Le fil cite la spec à la fois comme
   `c.5559274024` (ligne « Livraison du grain claimé (c.5559274024) ») et comme `c.5559310981`
   (l'[OVERRIDE] du 31/10 : « conversion en spec du capstone (c.5559310981, po-2027) » ; la revue
   consultant Argumentum la cite aussi comme « le jalon J3 de la spec »). Les deux renvoient au
   même événement de conversion ; le fil ne tranche pas lequel est l'identifiant canonique.
   Conservé tel quel : les deux sont cités, sans fusion.
2. **Orthographe des verdicts.** Forme accentuée dans la spec, forme ASCII dans le code et les
   artefacts (§ 3). Conservées les deux, sans en élire une.
3. **Palier 20 vs 21.** Contradiction entre deux notes de conception de `main`, dont l'une
   subordonne l'inversion à une confirmation qui n'est pas donnée (§ 8). Conservée ; l'arbitrage
   est nommé comme n'appartenant pas à ce document.
4. **Portée du périmètre de J3.** L'[OVERRIDE] énumère les items de J3 ; la revue consultant du
   21/10 et la release du 12/11 relèvent que deux de ces items (« test de corrélation croisé »,
   « matrice de dissociation ») sont absents du carnet **et** absents de la note de conception
   approuvée #23786. Le fil ne dit pas si le design approuvé les a « remplacés » ou s'ils
   restent dus : la question est laissée ouverte, telle que posée.
5. **Statut du capstone vis-à-vis du contrat.** Une mesure du 21/11 soutient que le capstone du
   palier 20 est le capstone de l'ARC ARGUMENTATION et « ne préempte pas ce contrat » ;
   d'autres commentaires du même fil présentent le carnet comme la livraison de J3. Les deux
   lectures coexistent dans le fil ; la release du 12/11 tranche en faveur de « J3
   partiellement livré avec deux écarts nommés », sans que le fil n'écarte explicitement la
   ligne « hors-contrat ».
6. **Verdict J2 : expérimental ou structurel ?** L'arrêt J2 est le cas d'espèce de la clause 4
   (« si elle est lisible partout, la signature est non-discriminante : le publier tel quel »)
   et le pré-reg le classe `NON_DISCRIMINANT` (arbre, point 2) ; le commentaire d'arrêt précise
   que ce n'est pas un résultat expérimental mais un fait **structurel**. Les deux formulations
   sont conservées, avec leur qualification propre.
