# Pré-enregistrement — C4 de #30657 : le sujet « tend vers l'explication la plus simple »

> **Grade C explicite.** Ce document **scelle** le protocole de la revendication **C4** de l'issue [#30657](https://github.com/jsboige/CoursIA/issues/30657) **avant l'écriture du carnet de mesure**. Il suit la discipline de la veille de la série ICT : source primaire lue et archivée, pré-enregistrement commité avant l'implémentation, seuils et critères de réfutation fixés d'avance, verdict borné.
>
> **Cycle du 2026-12-06**, lane `myia-po-2027:CoursIA`. Carnet porteur : `MyIA.AI.Notebooks/IIT/ICT-Series/ICT-16b-ModeleLePlusSimple-MDL-Python.ipynb`.

## 1. Source primaire et archivage

**Source** : Giulio Ruffini, *Information, complexity, brains and reality (Kolmogorov Manifesto)*, Starlab Technical Note TN00054, 9 avril 2007, [arXiv:0704.1147](https://arxiv.org/abs/0704.1147), 68 pages.

**Copie archivée** (bibliography-hygiene) : `G:\Mon Drive\MyIA\IA\Bibliographie IA\InformationTheory\2007 - Ruffini - Information, complexity, brains and reality (Kolmogorov Manifesto) (arXiv 0704.1147, Starlab TN00054).pdf` — 612 174 octets, SHA-256 `ff47303e5ba445b116f74832b3f28d82f85b0542f6a34fed9dcd8c12d4552e72`, vérifié le 2026-12-06. Même copie que celle citée par C1 (PR #30664) et C2 (PR #30778) : un seul dépôt.

**Passage pivot (§2.8 « Presence », p. 41 du PDF, p. 40 imprimée), relu firsthand sur la copie archivée** (G.1 — rien n'est attribué depuis un résumé ; retours à la ligne et césure du texte imprimé rétablis) :

> « We state this as an hypothesis: Given alternative models for the sensorial input, a brain will select the simplest one it can construct. For example, in the “fake” hand experiments using a rubber arm, virtual, or mixed reality setup as described in [20], the subject will tend to select the simplest explanation. »

**Correction du 2026-12-07, après scellement** (lane `myia-po-2027:CoursIA`, commit séparé) : la citation ci-dessus et son attribution de section ont été rétablies sur la copie archivée. La version du 2026-12-06 donnait une citation absente du texte et l'attribuait au §2.1. Seuils, prédictions, table de verdict et verdict porté sont **inchangés**.

La **cohérence temporelle** que le banc dégrade par paliers a sa source ailleurs dans le même texte, dans l'introduction du chapitre 2 (« The Brain », p. 29 du PDF, juste avant le §2.1) : « Scientists trying to fool our senses in virtual reality environments (Presence researchers) know that synchronization, coherence, is a key aspect in a successful charade. » La prédiction directionnelle énoncée plus bas (§2 de ce document) est celle du banc : elle compose ces deux passages, Ruffini ne la formule pas en ces termes.

L'expérience de la **main de caoutchouc** et l'illusion de **Pinocchio** servent à Ruffini d'illustration : quatre explications de complexité croissante sont en concurrence pour les mêmes signaux (visuel + proprioceptif), et la plus simple l'emporte tant que la cohérence temporelle des deux flux tient.

## 2. Question falsifiable

Sur un banc **à deux flux** dont la cohérence temporelle se dégrade par paliers, un **critère MDL** — et lui seul, sans aucune règle écrite à la main — sélectionne-t-il l'hypothèse la plus simple quand les flux sont synchrones, et la délaisse-t-il quand ils cessent de l'être ?

La prédiction qualitative de Ruffini est directionnelle : plus l'asynchronie croît, moins le sujet doit choisir « c'est ma main ». Le banc la rend falsifiable en mesurant la **part de sélection** du candidat le plus simple, et **son contrôle négatif** : quand les deux flux n'ont aucune relation, le critère doit choisir « ma main bouge à sa façon », pas le candidat le plus simple.

## 3. Substrat (scellé)

**Deux flux discrets**, `v` (visuel) et `p` (proprioceptif), de longueur `T = 800`, sur l'alphabet `A = {0, 1, …, 6}` (7 symboles).

**Latent** : `s` est une marche aléatoire réfléchie sur `A` — `s_0 = 3`, `s_{t+1} = clip(s_t + e, 0, 6)`, `e ∈ {−1, 0, +1}` uniforme (graine du tirage). Un second latent `s'` de même loi, de **graine indépendante**, sert au scénario de contrôle.

**Génération** :

- `v_t = s_t` (le flux visuel montre le tracé) ;
- `p_t = s_{t−Δ} + bruit`, avec `Δ` le **décalage scellé du scénario** et `bruit` =, avec probabilité `0,10`, `±1` uniforme, puis clip sur `A` ;
- pour `t < Δ`, convention déclarée `s_{t−Δ} = s_0` (aucun symbole n'est inventé hors alphabet) ;
- **scénario « indépendant »** : `p_t = s'_t + bruit`, aucune relation avec `v`.

**Scénarios scellés, dans cet ordre** : `Δ = 0`, `Δ = 1`, `Δ = 2`, `Δ = 4`, `Δ = 8`, `indépendant`.

**Graines scellées** : `graine(scénario i, essai j) = 700000 + 1000·i + j`, `j ∈ {0, …, 19}` — **20 essais par scénario**, soit 120 exécutions. Le plancher de bruit utilise un second lot de 20 essais par scénario, `graine + 50000`.

## 4. Instrument (scellé, aucun seuil recalibré après mesure)

**Candidats** — quatre hypothèses de longueur de description croissante, chacune rendue par une décomposition en code à deux parties. Le coût d'un candidat est la **somme des `total_bits` de ses parties**, plus ses bits de paramètre déclarés. Tous les candidats paient `log2 4 = 2,0` bits pour se déclarer dans la famille (constante, elle s'annule dans la comparaison).

| Candidat | Forme | Parties codées | Bits de paramètre |
|---|---|---|---|
| **M1 — « c'est ma main »** | `p_t = v_t` | résidu `p_t − v_t`, alphabet `R = {−6, …, +6}` (13 symboles, déclaré d'avance) | `0` |
| **M2 — « ma main bouge à sa façon »** | `p` indépendant de `v` | `v` codé seul sur `A`, `p` codé seul sur `A` | `0` |
| **M3 — « on touche un objet externe, avec un délai »** | `p_t = v_{t−δ}` | résidu `p_t − v_{t−δ}` sur `R`, minimisé sur `δ ∈ {1, …, 8}` | `log2 8 = 3,0` |
| **M4 — « un dispositif complexe me trompe »** | aucune contrainte | couples `(v_t, p_t)` codés ensemble sur `A × A` (49 symboles) | `0` |

**Codage** : `ict.mdl.two_part_code(sequence, states_to_index=alphabet)` — le même organe que C1 et C2, aucune règle de MDL n'est réécrite. Les alphabets sont **fixés d'avance** et injectés dans les deux sens, si bien qu'aucun candidat ne profite d'un alphabet appris sur les données qu'il code.

**Sélection** : `argmin` du coût total du candidat, pour chaque essai. Aucune pondération, aucun a priori entre candidats au-delà des bits déclarés.

**Grandeur mesurée** : la **part de sélection** de chaque candidat, par scénario, sur les 20 essais.

**Plancher de bruit** : `NOISE = max` sur (scénario, candidat) de `|part_lot1 − part_lot2|` entre les deux lots indépendants de 20 essais. Seuls des écarts supérieurs à ce plancher sont interprétés.

**Contrôle de l'instrument (avant ce document, hors instance)** : un essai unique de fumigation `T = 50`, graine `7`, a servi à vérifier que `two_part_code` accepte les alphabets explicites `R` et `A × A` et rend des coûts finis et positifs. Ce contrôle porte sur **l'appel**, pas sur l'instance : aucune des 120 exécutions scellées n'a été lancée avant le commit de ce fichier.

## 5. Prédictions scellées

- **P1** — à `Δ = 0`, la part de sélection de **M1** est `≥ 0,60`.
- **P2** — à `Δ = 8`, la part de sélection de **M1** est `≤ 0,20`.
- **P3** — la part de M1 est **non croissante** le long de `Δ ∈ {0, 1, 2, 4, 8}`, à `1 × NOISE` près.
- **P4** (contrôle négatif) — dans le scénario **indépendant**, la part de **M2** est `≥ 0,50`.
- **P5** — là où M1 chute (`Δ ≥ 4`), la part de **M3** est `≥ 0,50`.

**Clause de réfutation, écrite dans l'issue et reprise telle quelle** : la revendication tombe si la sélection est **indépendante de l'asynchronie**. Opérationnellement : si `part(M1 | Δ=0) − part(M1 | Δ=8) < NOISE`, la chute n'est pas mesurable et C4 est **réfutée**.

## 6. Verdict de C4 sur #30657 (décidé avant mesure)

| Combinaison observée | Verdict porté sur C4 |
|---|---|
| P1 **et** P2 **et** chute `≥ 2 × NOISE` **et** P4 | **confirmée** : le critère MDL reproduit la prédiction qualitative, et son contrôle négatif discrimine |
| P1 **et** P2 **et** chute `≥ 2 × NOISE`, mais P4 manque | **partiellement confirmée** : la sélection suit l'asynchronie, mais le contrôle négatif ne tranche pas — le tableau est publié tel quel |
| P4 seule, ou P1/P2 seuls | **partiellement confirmée** : un côté du banc porte, l'autre non |
| chute `< NOISE` | **réfutée** : la sélection ne dépend pas de l'asynchronie |

Le carnet publie la **matrice complète** 6 scénarios × 4 candidats, les parts, `NOISE`, et les cinq verdicts — y compris quand ils contredisent la lecture attendue.

## 7. Ce que ce banc ne teste pas

- Il ne mesure **aucune illusion** : ni main de caoutchouc, ni Pinocchio, aucun sujet, aucun EEG. La vignette de Ruffini motive le banc ; elle n'est pas reproduite.
- Il ne dit rien de la **phenoménologie** de la possession d'un membre, ni du rôle du corps réel.
- Il ne compare pas `two_part_code` à un autre critère de sélection (BIC, AIC, validation croisée) : le critère est unique, et son plancher de bruit est mesuré, pas supposé.
- Il ne teste pas la **dynamique** de la croyance (pas de mise à jour séquentielle en ligne) : chaque essai est une sélection statique sur `T = 800`.
- Il ne prétend pas que quatre candidats épuisent les hypothèses d'un sujet réel : ce sont les quatre que le texte énumère pour la main de caoutchouc.

## 8. Angle mort déclaré

Le contrôle de fumigation du §4 a été joué avant le **commit** de ce document, sur une instance `T = 50` sans rapport avec les scénarios scellés. Il ne pouvait révéler aucune direction de résultat, mais il n'est pas rien : l'appel de l'organe sur les alphabets `R` et `A × A` était une condition de faisabilité. Un lecteur peut vérifier dans l'historique git que le commit de ce pré-enregistrement **précède** le commit du carnet exécuté.

Si l'implémentation du carnet révèle un défaut de ce protocole (convention de coût inapplicable, alphabet vide), l'amendement se fait par un commit **séparé et daté**, cité dans le corps de la PR, jamais par une réécriture silencieuse.
