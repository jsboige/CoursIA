# Pré-enregistrement — ICT-14c : « la douleur est une modélisation qui échoue » (C3 de #30657)

> **Statut.** Grade **T-pré-enregistrement** : scellage **avant** toute ligne de code exécutable. Ce document
> ne rapporte aucun résultat. Le carnet `ICT-14c-DouleurComplexiteNonCapturee-Python.ipynb` et ses cellules
> sont écrits **après** ce document ; le commit de ce document précède le premier commit du carnet dans
> l'historique de la branche, et l'ordre est vérifiable (`git log --diff-filter=A -- docs/ict/ruffini-c3-…md`
> contre le premier commit touchant le carnet).
>
> **Objet.** Le claim **C3** de [#30657](https://github.com/jsboige/CoursIA/issues/30657), lui-même dérivé de
> la résonance **R4** de l'issue : la sentence de Ruffini « Pain may be equated to poor modeling » et le flux
> d'alerte qui porterait « the uncaptured complexity ». Deux organes du dépôt existent séparément — la
> **valence** (`ict/valence.py`, ICT-12 : des animats dans un champ de valence) et la **surprise d'énergie
> libre** (`ict/free_energy.py`, ICT-14 : la surprise d'un modèle interne qui échoue) — et **leur couplage n'a
> jamais été mesuré**. Ce document scelle le protocole qui le mesure.

## Source primaire et claim mobilisé

- **Copie archivée** (lue avant toute attribution) :
  `G:\Mon Drive\MyIA\IA\Bibliographie IA\InformationTheory\2007 - Ruffini - Information, complexity, brains and reality (Kolmogorov Manifesto) (arXiv 0704.1147, Starlab TN00054).pdf`,
  §2.2. Les deux phrases mobilisées, verbatim : *« Pain may be equated to poor modeling »* ; le flux d'alerte
  y porte *« the uncaptured complexity »*. L'auteur qualifie lui-même son texte d'essai « somewhat chaotic,
  exploratory » : il n'y a **ni théorème, ni code** — c'est une thèse à mettre à l'épreuve, pas un résultat.
- **Claim testée, dans sa forme falsifiable** : dans un banc où un animat poursuit une source observée sous
  un modèle interne explicite, **les pas où son modèle se trompe le plus sont aussi les pas où la valence
  qu'il éprouve est la plus basse** — et cela se voit au niveau du pas, pas seulement entre régimes.
- **Contre-claim adversarial, écrit avant la mesure.** C'est le résultat que ce banc existe pour pouvoir
  rendre : **(A)** la corrélation intra-course est nulle : la douleur et l'échec du modèle n'ont pas de
  relation pas à pas, ils ne se rencontrent qu'au niveau agrégé des régimes ; **(B)** ou bien l'anticipation
  de précision *absorbe* le signal — un modèle qui sait qu'il ne sait pas ne souffre pas de ses erreurs, et
  « douleur = complexité non capturée » ne vaut que pour un modèle **non calibré**.
- **Non-claims.** Ce banc ne dit rien de la douleur d'un cerveau, ni d'un LLM. `ICT-47-PainAxisDistillation`
  mesure un **autre objet** (un axe linéaire dans le substrat d'un modèle de langue, avec pilotage causal) :
  le rapprochement des deux est une question ouverte, pas une équivalence. Rien ici ne teste la conscience,
  ni la thèse IIT : le texte de Ruffini n'en contient aucune.

## Substrat, verrouillé

Les deux organes existants, **inchangés** — aucune réimplémentation, aucune extraction demandée :

| Élément | Organe | Ce qui est employé |
|---|---|---|
| champ de valence | `ict/valence.py` | `valence_at`, `source_trajectory`, `simulate_reactive`, `simulate_phat`, `center_start` |
| modèles internes | `ict/valence.py` | `persistence_trajectory_2d` (le réactif : « la source sera là où elle est »), `phat_predicted_trajectory` (le `p_hat` : extrapolation à vitesse constante) |
| surprise | `ict/free_energy.py` | `adaptive_precision` (précision causale, EMA des erreurs **passées**), `gaussian_surprise` (NLL gaussienne, terme d'exactitude + terme de complexité) |

Paramètres **scellés** (défauts des organes, sauf mention) :

| Paramètre | Valeur | Rôle |
|---|---|---|
| taille du champ | `size = 64` | le domaine `[0, 64)²` |
| longueur | `n_steps = 600`, `burn = 100` | 500 pas par course dans toutes les statistiques |
| animat | `step = 0.8`, départ `center_start(64)` | défauts de l'organe |
| source | `speed = 0.8`, `noise = 0.25`, `reversal_p = 0.18` | défauts de l'organe |
| régimes | `balistique` (le modèle interne est exact), `erratique` (il est mis en défaut), `bruite` (descriptif) | les trois régimes opposés déjà mesurés par ICT-12 |
| obstacles | `[[16, 16], [48, 16], [32, 48]]`, fixes | la région de valence négative, seul lieu où la « douleur » est définie |
| horizon de prédiction | `lead = 1` pour les deux modèles | même horizon : comparable |
| lissage de vitesse | `alpha = 0.25` | défaut de `predict_source` |
| lissage de précision | `alpha_prec = 0.3` | défaut d'`adaptive_precision` |
| graines | `0, 1, 7, 42, 99` | convention maison, cinq courses par case (six cases = trente courses) |

**Les deux grandeurs appariées, par pas `t ≥ burn`.**

- **Valence éprouvée** `V_t = valence_at(pos_t, source_t, obstacles)` : le champ au point où l'animat se
  trouve, contre la source au même instant. `V_t < 0` = la répulsion d'un obstacle domine : c'est la
  définition opérationnelle de la « douleur » de ce banc, et elle est **programmée**, jamais apprise.
- **Surprise du modèle** `S_t` : le modèle de l'animat a produit en `t−1` une prédiction de la position de
  la source à `t` (`p̂_{t-1}`). L'erreur par coordonnée `e_t = source_t − p̂_{t-1}` alimente une variance
  causale `σ²_t = adaptive_precision(MSE_t)` (elle n'utilise que les erreurs **antérieures**) ; la surprise
  est la NLL gaussienne isotrope 2D, `S_t = Σ_d ½[(e_t,d)²/σ²_t + ln(2π σ²_t)]`, calculée par
  `gaussian_surprise` avec un `sigma` par coordonnée. `S_t` est donc **en unités de log-vraisemblance**,
  pas en bits : aucun seuil du protocole n'en dépend, seuls des ordres et des corrélations.

## L'instrument : deux contrôles joués AVANT le bras mesuré

Un instrument qui ne voit pas une relation construite ne peut pas la déclarer absente quand elle manque, et
un instrument qui en voit une dans du bruit invente. Les deux contrôles se jouent **avant** de lire les
cellules du banc, sur cinq graines, et conditionnent le verdict de la tranche.

| Bloc | Ce qui est construit | Attendu scellé |
|---|---|---|
| **C+ (contrôle positif)** | paire synthétique où la douleur **est** la surprise : `S'` = surprise mesurée d'une course réelle, `V' = −z(S') + bruit gaussien σ = 0.25` | Spearman `ρ(V', S') ≤ −0.9` sur **5/5** graines |
| **C0 (nul de l'instrument)** | même course, valence **décalée circulairement** de `n/2` pas par rapport à la surprise | `\|ρ\| < 0.1` sur **5/5** graines |

Si **C+** ou **C0** échoue : verdict de la tranche **INSTRUMENT NON INFORMATIF**, quelle que soit la valeur
des cellules du banc.

## Prédictions falsifiables, avec leurs bandes

Les corrélations sont des **Spearman** (rangs, robustes aux queues lourdes de la NLL) ; les intervalles sont
des **bootstraps par blocs de 25 pas, 2 000 rééchantillonnages**, parce que les pas d'une course sont
autocorrélés — un bootstrap i.i.d. fabriquerait des intervalles trop étroits (leçon déjà payée par la série).
Les statistiques « par course » sont moyennées sur les cinq graines et rapportées avec leur dispersion.

- **P1 — le couplage intra-course existe dans le régime où le modèle est mauvais.** Cellule `(p̂, erratique)` :
  `ρ(V, S)` **poolé** sur les cinq courses `≤ −0.3`, **et** borne supérieure de l'intervalle à 95 % `< 0`.
  Les cinq autres cellules sont **rapportées** sans condition : la prédiction ne porte que sur celle où le
  modèle interne est structurellement mis en défaut.
- **P2 — les pas de douleur portent plus de surprise que les autres.** Pour chaque course, contraste apparié
  `Δ = moyenne(S | V < 0) − moyenne(S | V ≥ 0)`, `Δ > 0`. Le nul est le **même contraste calculé sur 20
  décalages circulaires** de la valence : la bande est le 95ᵉ centile de ces 20 valeurs. Critère : `Δ` réel
  au-dessus de la bande sur **≥ 4/5 graines**, et au moins 20 pas de douleur par course (sinon la course est
  **exclue et comptée** ; `≥ 2` exclusions ⇒ **INSTRUMENT NON INFORMATIF** pour P2).
- **P3 — l'ignorance calibrée absorbe une part du signal.** Cellule `(p̂, erratique)`, même appariement :
  `ρ(V, e²)` (erreur brute) est **strictement plus négative** que `ρ(V, S)` (surprise pondérée par la
  précision). Si P1 tient **et** P3 tient, la lecture est : le couplage existe, mais une part en est retirée
  par la variance que le modèle revendique — « douleur = complexité non capturée » décrit alors un modèle
  **non calibré**, ce qui est exactement le contre-claim (B) du texte de Ruffini.
- **Refus global.** Si toutes les cellules ont `ρ > −0.1` **et** P2 échoue, le claim est **RÉFUTÉ** sur ce
  substrat : la valence et l'échec du modèle ne se couplent pas, et l'équation de Ruffini n'est pas
  opérationnelle ici.

## Verdicts — tri-état honnête

| Verdict | Condition |
|---|---|
| **CONFIRMÉ** | contrôles verts ; P1 tenue ; P2 tenue sur ≥ 4/5 graines |
| **RÉFUTÉ** | contrôles verts ; `ρ > −0.1` dans les six cellules **et** P2 tombée |
| **NON CONCLUANT** | tout le reste — y compris P1 tenue sans P2, ou l'inverse : les deux mesures ne testent pas la même chose, et le carnet le dit |
| **INSTRUMENT NON INFORMATIF** | C+ ou C0 échoue, ou les exclusions de P2 dépassent le seuil |

Chaque prédiction reçoit son verdict **séparément** (P1, P2, P3) : un verdict global ne fusionne jamais un
résultat distinct, et un échec de P3 est une **nuance mesurée**, pas un échec du claim.

## Ce que le banc ne peut pas dire

- La douleur d'un cerveau : la valence est un **champ programmé**, pas une expérience.
- La douleur d'un LLM : `ICT-47` mesure un axe linéaire dans un substrat de langue, avec son propre
  protocole ; ce banc-ci n'en dit rien, et ne prétend pas que les deux objets se rejoignent.
- Qu'un animat « souffre » : il minimise une surprise ; la phrase de Ruffini est une **définition** à
  tester, pas une théorie de la douleur.
- La direction causale : le banc mesure une **covariation** entre valence et surprise. Que la surprise
  *produise* la douleur, ou l'inverse, n'est pas testé ici.
