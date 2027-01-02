# Lean - Solveur mathématique et Vérification Formelle

<!-- CATALOG-STATUS
series: SymbolicAI-Lean
pedagogical_count: 75
breakdown: Lean=75
maturity: BETA=68, ALPHA=5, DRAFT=2
-->

[← SemanticWeb](../SemanticWeb/README.md) | [↑ SymbolicAI](../README.md) | [Planners →](../Planners/README.md)

Cette série introduit **Lean 4**, un assistant de preuves et langage de programmation fonctionnel basé sur la théorie des types dépendants. Le fil rouge va des fondations (types dépendants, mode tactique, Mathlib) vers l'état de l'art : assistance aux preuves par LLM et vérification formelle de réseaux de neurones, ports de théorèmes phares (théorème de Kochen-Specker / 18 vecteurs Cabello ; théorème du libre arbitre de Conway-Kochen ; finitude des dérivées symboliques de Brzozowski), théorie des nœuds (mouvements de Reidemeister, tricolorabilité de Fox, noeud de Conway et preuve de Piccirillo), hommages aux mathématiciens (Grothendieck et le langage grothendieckien dans Mathlib 4 ; John Conway, l'homme et l'oeuvre ; Bernhard Riemann en distillations calculées pour son bicentenaire — [Riemann 200](../../SciencesCalcul/Mathematiques/Riemann200/README.md)), et théorie de la décision (cohérence de de Finetti : le Dutch book comme témoin d'une incohérence).

## Aperçu — Lean en images

Six visualisations extraites des notebooks illustrent l'arc de la série : de l'assistance aux preuves par LLM et la vérification formelle de réseaux de neurones jusqu'aux automates de Conway (Game of Life) et à la théorie des nœuds (nœuds simples, couple de mutants Conway/Kinoshita-Terasaka, invariant d'Alexander). Provenance détaillée : [`MANIFEST.md`](assets/readme/MANIFEST.md).

### Assistance aux preuves et vérification formelle

L'état de l'art de la série : un LLM génère des preuves Lean, dont on mesure la performance sur un banc de théorèmes ([Lean-7b](Lean-07b-Examples-Python.ipynb)), puis [Lean-11b](Lean-11b-TorchLean-Python.ipynb) **borne numériquement** la robustesse d'un petit MLP via IBP et CROWN en Python ; [Lean-11](Lean-11-TorchLean-Lean.ipynb) importe le **vrai paquet [TorchLean](https://github.com/lean-dojo/TorchLean)** (public, MIT) via le lake `torchlean_lean/` de la série — tenseurs, `nn.Sequential!`, chaîne IBP prouvée (`runIBP_encloses_evalGraphRec`), export/import PyTorch — et la boucle est close bout-en-bout : Lean-11b exporte son `state_dict`, le CLI `lake exe torchlean_serie` le recharge et le recertifie côté Lean (bornes coïncidantes).

<p align="center">
  <a href="Lean-07b-Examples-Python.ipynb"><img src="assets/readme/lean-llm-examples.png" width="420" alt="Génération de preuves par LLM sur dix théorèmes Lean : 0 succès / 10 échecs — itérations, temps d'exécution et tokens consommés par théorème."></a>
</p>

<p align="center">
  <a href="Lean-11b-TorchLean-Python.ipynb"><img src="assets/readme/lean-torchlean.png" width="420" alt="Lean-11b : propagation IBP et CROWN en Python pour borner numériquement la robustesse d'un petit MLP (IBP conservatif, CROWN simplifié)."></a>
</p>

### Conway — Game of Life

L'hommage à John Conway passe par le Game of Life comme modèle de calcul ([GOL-01](../../SciencesCalcul/Informatique/Automata/GOL-01-Regles-Vie-Lean-Python.ipynb)), où Lean sert de certificat pour les structures et leurs périodes.

<p align="center">
  <a href="../../SciencesCalcul/Informatique/Automata/GOL-01-Regles-Vie-Lean-Python.ipynb"><img src="assets/readme/lean-conway-gol.png" width="420" alt="Conway Game of Life : le self-replicator Gemini (Andrew Wade, 2010)."></a>
</p>

### Théorie des nœuds

La série dédiée (companion `knot_lean`) développe trois vues complémentaires : les nœuds les plus simples classés par nombre de croisements ([Lean-17a](../../SciencesCalcul/Mathematiques/Noeuds/KNOTS-01-Conway-Proofs-Lean-Python.ipynb)), le couple de mutants Conway (11n34) / Kinoshita-Terasaka (11n42) dont Lisa Piccirillo prouva que seul le second borne un disque lisse (slice), puis le polynôme d'Alexander — trivial (= 1) pour ce couple, et donc incapable à lui seul de distinguer leur sliceness ([Lean-17b](../../SciencesCalcul/Mathematiques/Noeuds/KNOTS-02-Invariants-Python.ipynb)).

<p align="center">
  <a href="../../SciencesCalcul/Mathematiques/Noeuds/KNOTS-01-Conway-Proofs-Lean-Python.ipynb"><img src="assets/readme/lean-knot-conway.png" width="420" alt="Les trois premiers nœuds par nombre de croisements : nœud trivial (unknot), trèfle (3₁) et nœud de huit (4₁)."></a>
</p>

<p align="center">
  <a href="../../SciencesCalcul/Mathematiques/Noeuds/KNOTS-01-Conway-Proofs-Lean-Python.ipynb"><img src="assets/readme/lean-knot-piccirillo.png" width="420" alt="Nœuds mutants de Conway (11n34) et Kinoshita-Terasaka (11n42) : même polynôme d'Alexander (= 1), sliceness lisse différente."></a>
</p>

<p align="center">
  <a href="../../SciencesCalcul/Mathematiques/Noeuds/KNOTS-02-Invariants-Python.ipynb"><img src="assets/readme/lean-knot-invariants.png" width="420" alt="Polynômes d'Alexander Δ(t) du trèfle, du nœud de huit et du couple Conway/Kinoshita-Terasaka (Δ(t) = 1, trivial comme l'unknot)."></a>
</p>

## Fil de lecture — « Le charme et la marée »

Le travail Grothendieck de la série se lit aussi comme un parcours transversal, en cinq mouvements qui traversent les séries voisines : l'idée géométrique, le langage, les fragilités, les correspondances, puis le pont qui referme l'arc. Le récit complet — visuels, variantes et exercices — vit dans la section 9 de [Lean-15](Lean-15-Lean-Grothendieck-Visuel-Python.ipynb) ; l'itinéraire :

1. **L'idée** — quand une figure devient équation, puis preuve : [Geometry-01](../../SciencesCalcul/Mathematiques/Geometry/Geometry-01-From-Figure-To-Equation-Python.ipynb) et [Geometry-02](../../SciencesCalcul/Mathematiques/Geometry/Geometry-02-From-Equation-To-Proof-Python.ipynb).
2. **Le langage** — le vocabulaire grothendieckien (cribles, topologies, faisceaux) : [GROTH-02](../../SciencesCalcul/Mathematiques/Grothendieck/GROTH-02-Tribut-Python.ipynb), l'atelier [GROTH-03](../../SciencesCalcul/Mathematiques/Grothendieck/GROTH-03-Atelier-Python.ipynb), le companion formel [GROTH-04](../../SciencesCalcul/Mathematiques/Grothendieck/GROTH-04-Companion-Lean.ipynb), la visite visuelle [Lean-15](Lean-15-Lean-Grothendieck-Visuel-Python.ipynb).
3. **Les fragilités** — ce que le langage ne garantit pas : les trois fragilités de [GROTH-02](../../SciencesCalcul/Mathematiques/Grothendieck/GROTH-02-Tribut-Python.ipynb), la frontière des zéros avec Terjanian ([Serre100/07](../../SciencesCalcul/Mathematiques/Serre100/SERRE-07-zeros-fonctions-l-gaps-gue-Python.ipynb)) et Serre dans Mathlib ([Serre100/08](../../SciencesCalcul/Mathematiques/Serre100/SERRE-08-serre-dans-mathlib-Lean.ipynb)).
4. **Les correspondances** — les liens qui dépassent le langage : formes modulaires ([Langlands 01](../../SciencesCalcul/Mathematiques/Langlands/LANGLANDS-01-formes-modulaires-sl2z-hecke-Python.ipynb)), Moonshine et l'invariant j ([Langlands 02](../../SciencesCalcul/Mathematiques/Langlands/LANGLANDS-02-monstrous-moonshine-invariant-j-Python.ipynb)), la chaîne Serre100 de [09](../../SciencesCalcul/Mathematiques/Serre100/SERRE-09-congruences-tau-lacunarite-delta-Python.ipynb) à [15](../../SciencesCalcul/Mathematiques/Serre100/SERRE-15-quatre-carres-lagrange-Python.ipynb).
5. **Le pont** — de la géométrie à la cohomologie : Čech ([Serre100/03](../../SciencesCalcul/Mathematiques/Serre100/SERRE-03-cohomologie-cech-espaces-finis-Python.ipynb)), Yoneda ([Serre100/04](../../SciencesCalcul/Mathematiques/Serre100/SERRE-04-lemme-yoneda-categories-finies-Python.ipynb)), les lakes `grothendieck_lean` et `hecke_lean`, jusqu'au capstone [Lean-37](Lean-37-Capstone-Serre100-Python.ipynb).

### La ligne des cinq temps — les 18 carnets « outil »

Les 18 carnets « outil » de [LEAN_REALLOCATION.md](LEAN_REALLOCATION.md) §5 enseignent Lean lui-même ou en sont le compagnon d'outillage. On les lit sur une ligne de cinq temps, du plus amont au plus achevé :

1. **Spécification** — l'énoncé est posé et lisible, sans garantie que le reste suive.
2. **Recherche** — des candidats sont générés (tactique, LLM, agent, recherche best-first).
3. **Témoin** — un candidat est exhibé et exécuté : table, sortie, benchmark mesuré.
4. **Vérification** — le noyau (ou un REPL vivant) tranche le candidat, échec compris.
5. **Certificat** — la preuve est compilée et le noyau répond ; le carnet démontre au moins un théorème sans `sorry`.

Un `#check` ne prouve pas l'énoncé et un `#eval` seul ne certifie rien : le dernier temps est donc attesté sur une section ou un artefact précis, jamais sur le titre du carnet. Chaque ligne de la table est mesurée sur le carnet lui-même ; les limites sont explicites, et un carnet peut atteindre le Certificat sans être complet (exercices en queue, corpus étroit).

| Carnet | Ambition | Dernier temps attesté | Fondement | Limite explicite |
|---|---|---|---|---|
| [ANALYSE-11](../../SciencesCalcul/Mathematiques/Analyse/ANALYSE-11-Synthese-Transverse-Digestions-Python.ipynb) | Synthèse transverse des pilotes de digestion | **4 — Vérification** | Section 2.1 : 76 ancres re-vérifiées, 0 périmée, matrice pilote × point reconstruite | Grille de dix points ; couverture jugée, pas prouvée formellement |
| [Lean-01](Lean-01-Setup-Lean-Python.ipynb) | Installation et configuration de Lean 4 | **1 — Spécification** | Section « Configuration du kernel Python WSL » (dernier bloc exécutable du carnet) : installation automatique du kernel | Aucun énoncé Lean : les temps 2 à 5 sont non applicables |
| [Lean-02](Lean-02-Dependent-Types-Lean.ipynb) | Types dépendants et calcul des constructions | **4 — Vérification** | Sections 1 à 7 : le noyau répond aux `#check` de types dépendants ; le carnet ne démontre aucun `theorem` | Exercices non résolus en queue de carnet |
| [Lean-03](Lean-03-Propositions-Proofs-Lean.ipynb) | Propositions et preuves par construction | **5 — Certificat** | Section 9.3 : `de_morgan_1` et `de_morgan_2` démontrées sans `sorry` ; section 2.2 : `impl_trans` | Preuves par construction, sans Mathlib ; la direction constructive de De Morgan reste en `sorry` |
| [Lean-03b](Lean-03b-Formalized-Formal-Logic-Lean-Python.ipynb) | Pont propositionnel Tweety ↔ Lean | **4 — Vérification** | Section 3 : le lake `formal_logic_lean` compile `FormalLogic.Bridge` (build réussi) et le noyau répond à `#print axioms` sur les théorèmes du pont | Pas de transfert formel des équivalences ; fragment propositionnel fini |
| [Lean-04](Lean-04-Quantifiers-Lean.ipynb) | Quantificateurs et logique du premier ordre | **5 — Certificat** | Section 7.2 : `divides_trans` démontré sans `sorry` ; section 1.4 : `comm_add` | Quantificateurs sur `Nat`/`Prop` ; les exercices de la section 8 restent en `sorry` |
| [Lean-05](Lean-05-Tactics-Lean.ipynb) | Mode tactique | **4 — Vérification** | Sections 1 à 9 : chaque tactic enlève un but ; section 8.3 : `omega_example` clos par `omega`, section 8.2 : `decide_example` clos par `decide` | Classification par tactique d'ouverture ; pas de certificat global énoncé |
| [Lean-06](Lean-06-Mathlib-Essentials-Lean.ipynb) | Lecture et usage de Mathlib | **5 — Certificat** | Section 3.3 : `omega_demo1` et `omega_complex` prouvés par `omega` ; section 3.6 : `systeme_lineaire` par `omega` | Lecture de théorèmes Mathlib ; pas de preuve originale |
| [Lean-07](Lean-07-LLM-Integration-Lean-Python.ipynb) | Intégration des LLM à la preuve | **3 — Témoin** | Section 5.7 : `Resultat: SUCCES / Backend: subprocess` ; section 5.11 : génération réelle mesurée (4158 ms, 380 tokens) | AlphaProof/APOLLO illustrés, pas de campagne mesurée |
| [Lean-07b](Lean-07b-Examples-Python.ipynb) | Exemples progressifs et benchmarks | **4 — Vérification** | Section 7.8 : mesure par entrée du benchmark, un aller-retour REPL ; section 7.4 : échecs Mathlib mesurés | Corpus de 5 + 5 théorèmes ; l'exercice 3 est un stub vide (taux de succès 0 %) |
| [Lean-08](Lean-08-Agentic-Proving-Python.ipynb) | Agents autonomes pour la démonstration | **4 — Vérification** | Section 3 : verdict rendu par `LeanInteract`, REPL vivant (succès, échec et `sorry` détecté) | Identités arithmétiques sur `Nat` |
| [Lean-09](Lean-09-SK-Multi-Agents-Lean-Python.ipynb) | Multi-agents avec Semantic Kernel | **3 — Témoin** | Sections 4.1 à 4.4 : les quatre démonstrations multi-agents aboutissent ; l'agent vérificateur rapporte lui-même le verdict du compilateur (section 4.4 : « Vérification Lean : succès ») | Le verdict est rapporté par l'agent, sans `#print axioms` ; démonstrations en texte |
| [Lean-10](Lean-10-LeanDojo-Lean-Python.ipynb) | LeanDojo, ML/LLM pour la preuve | **3 — Témoin** | Section 12 : résumé des temps d'exécution du pipeline | Exercice 3 (pipeline LeanDojo → LLM → Lean) non résolu |
| [Lean-10b](Lean-10b-LeanDojo-v2-Pantograph-Lean-Python.ipynb) | Recherche de preuve best-first (Pantograph) | **2 — Recherche** | Exercice 3, fonction `recherche_best_first` en stub `async` | Recherche en construction ; aucune preuve complète attestée |
| [Lean-11](Lean-11-TorchLean-Lean.ipynb) | Réseaux formellement vérifiés (IBP) | **4 — Vérification** | Sections 2.3 et 3.4 : le noyau répond sur l'API réelle du paquet TorchLean (`#check nn.linear`, `#check mkModel`) ; le carnet ne démontre aucun `theorem` | Réseaux linéaires et ReLU ; exercices en queue |
| [Lean-11b](Lean-11b-TorchLean-Python.ipynb) | Implémentation Python des réseaux vérifiés | **3 — Témoin** | Implémentation Python exécutée ; trois exercices à compléter (1, 2 et 3) | Miroir Python : aucun certificat Lean dans le carnet |
| [VERIF-01](../../SciencesCalcul/Informatique/Verification/VERIF-01-Confiance-Preuves-Lean.ipynb) | Quand un certificat formel trompe | **4 — Vérification** | Section 2.1 : `fauxParTrou : False` — un `sorry` se déguise en `False` et le noyau le signale ; l'exercice 3 clôt le carnet (énoncé vrai : `∃ k, 1024 = 2 ^ k`) | Pédagogique : démonstration par contre-exemple, pas un audit de lake |
| [VERIF-04](../../SciencesCalcul/Informatique/Verification/VERIF-04-Calibration-Lean.ipynb) | Le lake `calibration_lean` par ses énoncés | **5 — Certificat** | Conclusion du carnet : trois des quatre modules du lake exécutés par le compilateur | Un module du lake sur quatre non exécuté |

## Navigation

Tous les notebooks incluent une **barre de navigation** en haut et en bas permettant de passer facilement d'un notebook à l'autre. Chaque notebook contient également un **Plan** avec des liens ancres vers chaque section.

## Modes d'exécution suggérés

| Mode | Notebooks | Temps | Description |
|------|-----------|-------|-------------|
| **Fondations** | 1-5 | ~3h | Base théorique complète (types, logique, tactiques) |
| **Avec Mathlib** | 1-6 | ~3h45 | Ajoute les tactiques Mathlib |
| **Intégration IA** | 1-7, 7b | ~5h | Ajoute LLMs, exemples et benchmarks |
| **Complet** | 1-12 | ~11h | Toutes les fonctionnalités incluant LeanDojo et théorème de sensibilité |
| **Avec Pilier 1.B** | 1-12, 13 | ~12h | Inclut le port Kochen-Specker (Cabello 18-vecteurs) - contextuality quantique |
| **Avec hommages** | 1-12, 13 (+ 13e), GROTH-02, 16, GOL-01 a GOL-07, Lean-16b | ~20h10 | Ajoute GROTH-02 (Grothendieck), Lean-16 (Conway, l'homme et l'oeuvre), GOL-01 (Conway, Game of Life), GOL-03 (Conway, Game of Life sur kernel Lean natif), Lean-16b (Conway, FRACTRAN sur kernel Lean natif), Lean-13e (Conway, théorème du libre arbitre - adossé à Lean-13), GOL-04 (Conway, canons - le barreau 2 de l'échelle des témoins Life), GOL-05 (tournée des motifs sur kernel natif), GOL-06 (translateur minuscule, Loi II) et GOL-07 (correction Hashlife sur kernel natif) |
| **Avec théorie des nœuds** | 1-12, 13, 15, 16, GOL-01, GOL-02, 13e, 17, 17a, 17b | ~18h00 | Ajoute Lean-17 (portail Conway 16 → KNOTS-01/02/03, mutation cellulaire vs mutation knot), Lean-17a (Conway, les nœuds et la preuve de Piccirillo) et Lean-17b (invariants : PD-codes, tricolorabilité de Fox, mouvements de Reidemeister) - companion `knot_lean` |

## Structure

### Partie 1 : Fondations (basé sur PDF de référence)

| # | Notebook | Contenu | Durée |
|---|----------|---------|-------|
| 0 | [Lean-00-Entrer-Par-Le-Jeu-Python](Lean-00-Entrer-Par-Le-Jeu-Python.ipynb) | Entrer dans Lean par le jeu : installer et lancer le Natural Number Game 4 (nng4), lire un niveau par l'API du jeu, table monde → carnet de la série, ce que le jeu cache | 45 min–1 h (1er lancement) |
| 1 | [Lean-01-Setup-Lean-Python](Lean-01-Setup-Lean-Python.ipynb) | Installation elan, kernel Jupyter, vérification | 15 min |
| 2 | [Lean-02-Dependent-Types-Lean](Lean-02-Dependent-Types-Lean.ipynb) | Calcul des Constructions, types, polymorphisme, déclarer ses propres types (`inductive`, `structure`, `deriving`) | 40 min |
| 3 | [Lean-03-Propositions-Proofs-Lean](Lean-03-Propositions-Proofs-Lean.ipynb) | Prop, connecteurs, Curry-Howard, preuves par termes | 45 min |
| 3b | [Lean-03b-Formalized-Formal-Logic-Lean-Python](Lean-03b-Formalized-Formal-Logic-Lean-Python.ipynb) | Pont Tweety ↔ Lean : les mêmes formules exécutées par le raisonneur et certifiées par le noyau (table par mondes possibles, validité/contre-modèle/preuve, métathéorèmes Tait consommés) - companion du lake `formal_logic_lean` (Foundation piné) | 45 min |
| 4 | [Lean-04-Quantifiers-Lean](Lean-04-Quantifiers-Lean.ipynb) | forall, exists, égalité, arithmétique Nat | 40 min |
| 5 | [Lean-05-Tactics-Lean](Lean-05-Tactics-Lean.ipynb) | Mode tactique, apply/exact/intro/rw/simp | 50 min |

### Partie 2 : État de l'art et intégration IA

| # | Notebook | Contenu | Durée |
|---|----------|---------|-------|
| 6 | [Lean-06-Mathlib-Essentials-Lean](Lean-06-Mathlib-Essentials-Lean.ipynb) | Mathlib4, tactiques ring/linarith/omega, recherche | 45 min |
| 7 | [Lean-07-LLM-Intégration](Lean-07-LLM-Integration-Lean-Python.ipynb) | LeanCopilot, AlphaProof, patterns LLM-Lean | 50 min |
| 7b | [Lean-07b-Examples-Python](Lean-07b-Examples-Python.ipynb) | Exemples progressifs, benchmarks, cas pratiques | 40 min |
| 8 | [Lean-08-Agentic-Proving-Python](Lean-08-Agentic-Proving-Python.ipynb) | Agents autonomes, APOLLO, problèmes Erdos | 55 min |
| 8b | [Lean-08b-Erdos-Formal-Conjectures-Lean](Lean-08b-Erdos-Formal-Conjectures-Lean.ipynb) | Companion **natif** (kernel Lean) : le programme Erdős et le pattern conjecture-as-sorry — EGZ importé de Mathlib (`#print axioms` = `[propext, Classical.choice, Quot.sound]`), équation d'Erdős–Moser restatée (`[sorryAx]` visible), témoin calculé dans `ZMod 3` | 25 min |
| 8c | [Lean-08c-TauCeti-Feuille-Route-Noyau-Grille](Lean-08c-TauCeti-Feuille-Route-Noyau-Grille-Lean-Python.ipynb) | Tau Ceti en kernel : lecture d'une feuille de route réelle et de son rapport généré (couches et états), paquet épinglé Tau Ceti + Mathlib dont le noyau vérifie un énoncé, boucle proposition de modèle → verdict du noyau → grille de relecture écrite, témoin négatif refusé par le noyau | 2 h |
| 9 | [Lean-09-SK-Multi-Agents-Lean-Python](Lean-09-SK-Multi-Agents-Lean-Python.ipynb) | Semantic Kernel, orchestration multi-agents | 45 min |
| 10 | [Lean-10-LeanDojo-Lean-Python](Lean-10-LeanDojo-Lean-Python.ipynb) · [jumeau C#](Lean-10-LeanDojo-Lean-CSharp.ipynb) | LeanDojo: tracing, theorems, Dojo interactif ; jumeau C# : pont Python.NET 3.1.0 vers l'organe `lean_runner.py` (LeanDojo 2.2.0 + Lean 4), tracing et exécution Lean réellement calculés | 45 min |
| 10b | [Lean-10b-LeanDojo-v2-Pantograph-Lean-Python](Lean-10b-LeanDojo-v2-Pantograph-Lean-Python.ipynb) · [jumeau C#](Lean-10b-LeanDojo-v2-Pantograph-Lean-CSharp.ipynb) | LeanDojo-**v2** : base dynamique (`DynamicDatabase`, curriculum random/novel_premises), serveur RPC **Pantograph** (but → tactique → état, pas à pas et preuve entière `check_compile`), pipeline « tracage → politique → vérification Lean » qui réalise l'exercice 3 de Lean-10 ; port pédagogique .NET à données citées, sans exécution Lean en C# | 40 min |
| 11 | [Lean-11-TorchLean-Lean](Lean-11-TorchLean-Lean.ipynb) | TorchLean: réseaux de neurones vérifiés, IBP, CROWN | 1h30-2h |
| 11b | [Lean-11b-TorchLean-Python](Lean-11b-TorchLean-Python.ipynb) | Implémentation Python des algorithmes de vérification (IBP, CROWN) | 1h30-2h |
| 11c | [Lean-11c-Escalier-Algebre-Lineaire-Lean](Lean-11c-Escalier-Algebre-Lineaire-Lean.ipynb) | Capstone escalier vers la sous-série [LINEAR](../../SciencesCalcul/Mathematiques/AlgebreLineaire/README.md) : le socle d'algèbre linéaire d'Axler interrogé en kernel natif (dépendance 2.19, Grassmann 2.43, théorème du rang 3.21), empreinte `#print axioms` honnête — théorèmes du texte vs 4 sorry-cibles de la baseline CI du lac `linear_lean` | 25 min |
| 12 | [Lean-12-Sensitivity-Theorem-Lean-Python](Lean-12-Sensitivity-Theorem-Lean-Python.ipynb) | théorème de sensibilité (Huang 2019), hypercube, signing matrix, port Lean 4 | 60 min |
| 12b | [Lean-12b-Sensitivity-Theorem-Lean](Lean-12b-Sensitivity-Theorem-Lean.ipynb) | Companion **natif** (kernel Lean) : preuve formelle 0-sorry de Huang dans le lake `sensitivity_lean`, `#check` + `#print axioms` rendus in-kernel (UNLOCK c.127, jonction Mathlib #2611) | 45 min |
| 12c | [Lean-12c-Tensor-Product-Representations-Lean](Lean-12c-Tensor-Product-Representations-Lean.ipynb) | Companion **natif** (kernel Lean) : l'algèbre TPR du lake `sensitivity_lean` exécutée in-kernel — quatre théorèmes de `Sensitivity.TPR` (unbinding exact `tprUnbind_bind`, chirurgie de constituant `tprSurgery`, lecture par le décodeur `tprSurgery_readout`, stabilité sous approximation `tprUnbind_approx`), `#print axioms` sans `sorryAx`, frontière épistémique prouvé/hypothèse, jumeau empirique [SL-13 — DISCOVER/TPR](../../ML/ApprentissageSymbolique/SL-13-Discover-TPR-Python.ipynb) et 3 exercices (certificats entiers) | 35 min |

### Partie 3 : théorèmes phares (ports complets)

| # | Notebook | Contenu | Durée |
|---|----------|---------|-------|
| 13 | [Lean-13-Kochen-Specker-Lean-Python](../../SciencesCalcul/Physique/InformationQuantique/Lean-13-Kochen-Specker-Lean-Python.ipynb) | théorème de Kochen-Specker (1967), preuve Cabello 18 vecteurs, parité, contextuality quantique ; section 9 : digest CGLMP (OQP 27) - généralisation qudit du CHSH des carnets 13b-13d, borne locale 2 vérifiée par énumération exhaustive, valeur quantique croissante vers 2,97 (descendu en sous-série [INFORMATIONQUANTIQUE](../../SciencesCalcul/Physique/InformationQuantique/README.md)) | 85 min |
| 13b | [Lean-13b-CHSH-Tsirelson-Lean](../../SciencesCalcul/Physique/InformationQuantique/Lean-13b-CHSH-Tsirelson-Lean.ipynb) | Companion **natif** du lake `conway_lean` : la borne de Tsirelson exécutée in-kernel — `#check` de la signature exacte (7 classes de types + `IsCHSHTuple`, conclusion `≤ (2 * √2) • 1`), `#print axioms` = `[propext, Classical.choice, Quot.sound]` sans `sorryAx`, frontière classique mesurée (score `2` atteint, mélange équilibré → `0`), contrôle positif de kernel contre le REPL muet (#11874) et 3 exercices (descendu en sous-série [INFORMATIONQUANTIQUE](../../SciencesCalcul/Physique/InformationQuantique/README.md)) | 30 min |
| 13c | [Lean-13c-CHSH-Landau-Saturation-Lean](../../SciencesCalcul/Physique/InformationQuantique/Lean-13c-CHSH-Landau-Saturation-Lean.ipynb) | Companion **natif** du lake `conway_lean` : la saturation de Tsirelson exécutée in-kernel — `#check` de l'égalité centrale `chshOperator A₀ A₁ B₀ B₁ = (2 * √2) • 1` (égalité exacte, pas un majorant : la borne de Lean-13b devient un maximum démontré), `#print axioms` = `[propext, Classical.choice, Quot.sound]` sans `sorryAx`, témoin de Pauli (`sigmaZ`, `sigmaX`, `B₀`, `B₁` en `Matrix (Fin 2) (Fin 2) ℝ`), forme spectrale bilatérale (`2√2` sur la diagonale), anticommutateur, critère de Landau vérifié sur le témoin (spectre ±1) et 3 exercices (descendu en sous-série [INFORMATIONQUANTIQUE](../../SciencesCalcul/Physique/InformationQuantique/README.md)) | 25 min |
| 13d | [Lean-13d-CHSH-Indeterminisme-Lean](../../SciencesCalcul/Physique/InformationQuantique/Lean-13d-CHSH-Indeterminisme-Lean.ipynb) | Companion **natif** du lake `conway_lean` : la route statistique vers l'indéterminisme exécutée in-kernel — modèle local déterministe du jeu CHSH en vocabulaire FWT (`AliceResponse`/`BobResponse` : fonctions de l'état caché, localité par signature, l'analogue structurel de MIN), frontière locale état par état (`|realizedScore| = 2`, délégué à `classical_abs_score`), écart de Tsirelson `2 < 2√2` et conclusion `chsh_indeterminism` (aucun modèle local déterministe ne réalise un score `> 2` en réels — la même conclusion que le théorème du libre arbitre, obtenue par l'argument statistique), tableau comparatif des deux routes (contextuelle vs statistique) et 3 exercices (descendu en sous-série [INFORMATIONQUANTIQUE](../../SciencesCalcul/Physique/InformationQuantique/README.md)) | 25 min |
| 13e | [Lean-13e-Conway-Theoreme-Libre-Arbitre-Lean-Python](../../SciencesCalcul/Physique/InformationQuantique/Lean-13e-Conway-Theoreme-Libre-Arbitre-Lean-Python.ipynb) | théorème du libre arbitre (Conway-Kochen) : les trois axiomes SPIN/TWIN/MIN en profondeur, argument en deux temps (1 particule via Kochen-Specker, puis 2 particules via TWIN), ce que le théorème dit et NE dit PAS, port formel adossé à `FreeWillTheorem.lean` (chaîne de réduction `free_will_theorem -> fwt_single_particle -> kochen_specker`, 0 sorry), registre d'extensibilité (descendu en sous-série [INFORMATIONQUANTIQUE](../../SciencesCalcul/Physique/InformationQuantique/README.md)) | 40 min |
| 13f | [Lean-13f-Correlation-Bell-Vide-Lean-Python](../../SciencesCalcul/Physique/InformationQuantique/Lean-13f-Correlation-Bell-Vide-Lean-Python.ipynb) | corrélation de Bell du vide (OQP 12, Turturean 2026) : la quantité β de Summers-Werner (bornes 1 et √2, le facteur ½ par rapport au score des carnets 13b-13d), prérequis QFT self-contained (corrélateur du vide m·K₁(mr)/(4π²r), décroissance exponentielle), organe CHSH du lake `conway_lean` inventorié par lecture des sources sans réimplémentation, jouet structurel à deux qubits (fenêtre intriqué-sans-violation entre ξ·ln(√2) et ξ·ln(3)), théorème de la coupure à séparation finie (L ≥ C\*·R ⟹ β = 1, réponse négative au problème 12), statut de la formalisation Lean 4 amont (six énoncés de `Challenge.lean`, audit d'axiomes) et lecture honnête d'un préprint issu d'agents IA (descendu en sous-série [INFORMATIONQUANTIQUE](../../SciencesCalcul/Physique/InformationQuantique/README.md)) | 45 min |
| 13g | [Lean-13g-CGLMP-Mesures-Optimales-Lean-Python](../../SciencesCalcul/Physique/InformationQuantique/Lean-13g-CGLMP-Mesures-Optimales-Lean-Python.ipynb) | mesures CGLMP optimales sur états maximalement intriqués (OQP 27, Turturean-Bao 2026) : le joueur numérique aux conventions de la formalisation amont (résidu B.1, `I_d = 4 − 2S_d/(d−1)`), atteinte **Mesurée** de la forme fermée pour d = 2..8 (d = 2 : 2√2, lien Tsirelson 13b/13c), borne locale 2 par énumération exhaustive des profils déterministes, théorème de classification cité (Th. 1 et 3 : mesures à phase de Fourier, cas d'égalité n = d·k vérifié sur Φ₆ par structure Π⊗I_k), seuil du témoin sous bruit uniforme v_c = 2/I_F(d), contre-résultats d = 2^m (bruit m ≥ 955, discrimination KL m ≥ 41), inventaire des 12 théorèmes de `Challenge.lean` (descendu en sous-série [INFORMATIONQUANTIQUE](../../SciencesCalcul/Physique/InformationQuantique/README.md)) | 45 min |
| 13h | [Lean-13h-Maps-PPT-Borne-Lean-Python](../../SciencesCalcul/Physique/InformationQuantique/Lean-13h-Maps-PPT-Borne-Lean-Python.ipynb) | digest OQP 38 (Turturean-Bao 2026) : la conjecture « PPT au carré » est fausse — deux maps PPT peuvent composer en une map non entanglement breaking (contre-exemple OpenAI 09/2026 sur M₁₀) — mais la composition de 2(d−1) maps PPT est toujours EB ; vocabulaire auto-contenu (transposition partielle, matrice de Choi, PPT opérateur vs map, entanglement breaking), famille jouet Werner–Holevo où la fenêtre PPT, la loi de composition fermée (formule vérifiée à 8,9e−16) et le carré des poids symétrique/antisymétrique se mesurent numériquement, lecture du `Challenge.lean` amont (13 théorèmes en `sorry`, 4 énoncés principaux cités par ligne), inventaire du lake `conway_lean` (aucune déclaration PPT/Choi — le vide mesuré) et 3 exercices (descendu en sous-série [INFORMATIONQUANTIQUE](../../SciencesCalcul/Physique/InformationQuantique/README.md)) | 45 min |
| 13i | [Lean-13i-JeuxNonLocaux-I3322-Lean-Python](../../SciencesCalcul/Physique/InformationQuantique/Lean-13i-JeuxNonLocaux-I3322-Lean-Python.ipynb) | jeux non locaux après CHSH : I3322 (3 mesures binaires/parti, borne locale 4) recalculé sur CPU par le see-saw itératif de Pál–Vértesi (2010, arXiv 1006.3032) — état/Alice/Bob, **validé sur CHSH** (2√2, écart 9e−16), valeur quantique I3322 **Mesurée plate** en dimension (S = 7.04932698, V = S/16 = 0.44058294, saturée aux qubits d=2, inchangée à d=16), budget de précision (cible 0.2508753845 du site à 0.000875 / 0.35 % du max qubit 1/4), annonces finite.works + 4 préprints arXiv **Annoncées** (non-atteinte en dim. finie, Θ(log(1/ε)) — non relues, non tranchées) et 3 exercices (descendu en sous-série [INFORMATIONQUANTIQUE](../../SciencesCalcul/Physique/InformationQuantique/README.md)) | 45 min |
| 14 | [Lean-14-Finiteness-Derivatives-Lean-Python](Lean-14-Finiteness-Derivatives-Lean-Python.ipynb) | Dérivées symboliques de Brzozowski : la finitude des dérivées qui garantit le matching linéaire (langages rationnels, automates) | 25 min |
| 14b | [Lean-14b-Finiteness-Lean](Lean-14b-Finiteness-Lean.ipynb) | Companion **natif** (kernel Lean) : les 7 déclarations du lake `finiteness_lean` (`Regex`, `nullable`, `deriv`, `derivWord`, `accepts`, `aStar`, `abWord`) re-déclarées fidèlement (kernel sans oleans), vérifiées et exécutées in-kernel, finitude observée sur une regex à union (6 préfixes → 4 dérivées distinctes) | 20 min |

### Partie 4 : Hommages mathématiciens

| # | Notebook | Contenu | Durée |
|---|----------|---------|-------|
| GROTH-02 | [Grothendieck/GROTH-02-Tribut-Python](../../SciencesCalcul/Mathematiques/Grothendieck/GROTH-02-Tribut-Python.ipynb) | Langage grothendieckien dans Mathlib 4 : catégories/foncteurs, cribles et topologies de Grothendieck, faisceaux, schémas, site de Zariski, morphismes étales/lisses | 45 min |
| GROTH-03 | [Grothendieck/GROTH-03-Atelier-Python](../../SciencesCalcul/Mathematiques/Grothendieck/GROTH-03-Atelier-Python.ipynb) | Atelier pratique Grothendieck : cribles, topologies et faisceaux en exercices (compagnon `grothendieck_lean`, fait suite à GROTH-02) | 50 min |
| GROTH-04 | [Grothendieck/GROTH-04-Companion-Lean](../../SciencesCalcul/Mathematiques/Grothendieck/GROTH-04-Companion-Lean.ipynb) | Companion formel natif du lake `grothendieck_lean` en kernel `lean4-wsl` : les modules du lake visités par leurs énoncés qui compilent (Yoneda, forme flèche Covers*, faisceautisation, Čech, Mayer-Vietoris, Zariski), 0 sorry attesté par `#print axioms` | 40 min |
| 15 | [Lean-15-Lean-Grothendieck-Visuel-Python](Lean-15-Lean-Grothendieck-Visuel-Python.ipynb) · [jumeau C#](Lean-15-Lean-Grothendieck-Visuel-CSharp.ipynb) | Visite guidée visuelle des abstractions grothendieckiennes : sept figures Python autonomes (catégories et foncteurs, cribles, topologie de Grothendieck, faisceaux, Yoneda, site de Zariski, synthèse) et trois exercices sur données manipulables (fermeture d'un crible, compatibilité d'une famille de sections, critère de recouvrement par le pgcd) — aucun kernel Lean requis | 35 min |
| 15b | [Lean-15b-Monodromie-Groupe-Fondamental-Lean-Python](Lean-15b-Monodromie-Groupe-Fondamental-Lean-Python.ipynb) | Monodromie et groupe fondamental — le plan épointé à l'œuvre : volet preuve de la fenêtre 7-bis, transport d'un objet algébrique le long d'une boucle autour d'une singularité ; le module `Grothendieck.Monodromie` du lac `grothendieck_lean` piloté depuis le kernel `lean4-wsl`, `sorry` compté à zéro avant lecture | 45 min |
| 16 | [Lean-16-Conway-Homme-et-Oeuvre-Lean-Python](Lean-16-Conway-Homme-et-Oeuvre-Lean-Python.ipynb) · [jumeau C#](Lean-16-Conway-Homme-et-Oeuvre-Lean-CSharp.ipynb) · [jumeau Rust](Lean-16-Conway-Homme-et-Oeuvre-Lean-Rust.ipynb) | Conway, l'homme et l'oeuvre : biographie et style singulier (le jeu comme méthode) ; panorama des grands résultats (nombres surréels, groupes de Conway & Monstrous Moonshine, réseau de Leech, polynôme de Conway, Doomsday, Look-and-Say, FRACTRAN, problème de l'Ange, Sprouts, théorème du libre arbitre) ; premières noix crackées exécutées depuis conway_lean (Doomsday, Look-and-Say, Nim, Angel, Life - 0 sorry) — le jumeau C# lit le même lac depuis .NET, fait compter les `sorry` par l'organe canonique du dépôt et recalcule les valeurs que Lean certifie dans ses `#eval` | 50 min |
| GOL-01 | [JeuDeLaVie/GOL-01-Regles-Vie-Lean-Python](../../SciencesCalcul/Informatique/Automata/GOL-01-Regles-Vie-Lean-Python.ipynb) | Hommage à John Conway : Game of Life as Computation, Doomsday, FRACTRAN, Look-and-Say, Nim, Angel | 60 min |
| GOL-02 | [JeuDeLaVie/GOL-02-Golly-Python](../../SciencesCalcul/Informatique/Automata/GOL-02-Golly-Python.ipynb) | Game of Life : les 3 piliers en images (compagnon Golly, simulation Python propre - la certification formelle vit dans GOL-03/GOL-05) | 45 min |
| GOL-03 | [JeuDeLaVie/GOL-03-Vie-Lean](../../SciencesCalcul/Informatique/Automata/GOL-03-Vie-Lean.ipynb) | Game of Life sur **kernel Lean natif** (`lean4-wsl`) : grille, règle B3/S23, moteur `step`/`evolve`, motifs (bloc, clignoteur, planeur) et faits certifiés par `decide`/`native_decide`, sans axiome `sorry` | 40 min |
| 16b | [Lean-16b-Conway-FRACTRAN-Lean](Lean-16b-Conway-FRACTRAN-Lean.ipynb) | FRACTRAN sur **kernel Lean natif** (`lean4-wsl`) : type `Frac` (preuve `den > 0`), moteur `fracMulNat`/`fractranStep`/`fractranRun`, programmes (doubler, diviser) et le générateur de nombres premiers de Conway (14 fractions), faits certifiés par `decide` sans axiome `sorry` | 40 min |
| GOL-04 | [JeuDeLaVie/GOL-04-Canons-Python](../../SciencesCalcul/Informatique/Automata/GOL-04-Canons-Python.ipynb) | Barreau 2 de l'échelle des témoins Life (#12223) : la source périodique (canon de Gosper) — reconnaître (période 30, transitoire 0, cadence d'émission 30 mesurées), générer (recherche bornée 3 000 soupes, zéro calibré par contrôle positif), certifier (prédicat `core (evolve 30 gosper_gun) = core gosper_gun` évalué `#eval` sur horizons 30/60/90 depuis le lake), barreaux 3-4 nommés hors d'atteinte | 45 min |
| GOL-05 | [JeuDeLaVie/GOL-05-Pattern-Tour-Lean](../../SciencesCalcul/Informatique/Automata/GOL-05-Pattern-Tour-Lean.ipynb) | La tournée des motifs du Jeu de la Vie en compagnon formel **natif** (kernel `lean4-wsl`) : les théorèmes de `Conway.Life.PatternTour` importés et exécutés in-kernel (still lifes, oscillateurs, vaisseaux — égalités `Bool` réduites par le noyau, `#print axioms` en transparence) | 40 min |
| GOL-06 | [JeuDeLaVie/GOL-06-Translateur-Life-Python](../../SciencesCalcul/Informatique/Automata/GOL-06-Translateur-Life-Python.ipynb) | Synthèse d'un translateur minuscule : franchir la Loi II (recoordonner, passer du vérificateur au constructeur) — énumération SAT sur grille bornée du motif T (vitesse (2,-2), période 8), sérialisation JSON vers Lean | 40 min |
| GOL-07 | [JeuDeLaVie/GOL-07-Hashlife-Correctness-Lean](../../SciencesCalcul/Informatique/Automata/GOL-07-Hashlife-Correctness-Lean.ipynb) | Compagnon formel **natif** (kernel `lean4-wsl`) des modules de correction Hashlife de `conway_lean` : cône de lumière (`chebDist`, `lightCone_subset_of_le`), MacroCell (niveaux, `emptyOfLevel`), les 4 murs NE/NW/SW/SE (`p4_*_membership_arm`), théorème de marge (`hashlife_correct_margin` + contre-exemples `cexBlock1`), `GridCanonical`, batterie adverse, `DecideProbe`, `Novelty` — imports exécutés in-kernel, transparence axiomatique `#print axioms` | 45 min |
| GOL-08 | [JeuDeLaVie/GOL-08-Loi-II-Translateur-Life-Python](../../SciencesCalcul/Informatique/Automata/GOL-08-Loi-II-Translateur-Life-Python.ipynb) | La Loi II sur substrat Life : synthèse d'un translateur par énumération bornée, vérificateur indépendant, et certificat d'impossibilité scopé quand la famille est vidée | 30 min |
| GOL-09 | [JeuDeLaVie/GOL-09-Perplexite-Structurelle-Hashlife-Python](../../SciencesCalcul/Informatique/Automata/GOL-09-Perplexite-Structurelle-Hashlife-Python.ipynb) | Capstone perplexité structurelle : l'instrument `scripts/hashlife/k_trajectory.py` (entropie LZ fenêtrée) mesure la dissolution contre l'auto-entretien, bornes de taille de programme publiées à l'appui | 15 min |

### Partie 5 : Théorie des noeuds

| # | Notebook | Contenu | Durée |
|---|----------|---------|-------|
| 17 | [Lean-17-Conway-Bridge-to-Knots-Python](Lean-17-Conway-Bridge-to-Knots-Python.ipynb) · [Version C#](Lean-17-Conway-Bridge-to-Knots-CSharp.ipynb) | **Portail/escalier** : le pont entre Conway (16) et KNOTS-01/02/03 (17a/b/c). La mutation de moitié du planeur Life modifie la population (5 → 8) ; elle se distingue de la symétrie axiale complète. Le couple Conway/Kinoshita–Terasaka partage Δ(t)=1 mais diffère par la sliceness lisse : K11n34 est topologiquement slice, mais pas slice lisse. Le Python illustre les nœuds avec SnapPy ; le port C# BCL recalcule les mesures Life et cite les faits topologiques. Stubs d'exercices C.1 | 30 min |
| KNOTS-01 | [../../SciencesCalcul/Mathematiques/Noeuds/KNOTS-01-Conway-Proofs-Lean-Python](../../SciencesCalcul/Mathematiques/Noeuds/KNOTS-01-Conway-Proofs-Lean-Python.ipynb) | Conway, les nœuds et la preuve de Piccirillo : le noeud de Conway (11n34), slice-genre et nombre de dénouement, contexte de la preuve (Piccirillo 2020, le noeud de Conway n'est pas slice) - hommage narratif | 40 min |
| KNOTS-02 | [../../SciencesCalcul/Mathematiques/Noeuds/KNOTS-02-Invariants-Python](../../SciencesCalcul/Mathematiques/Noeuds/KNOTS-02-Invariants-Python.ipynb) | Invariants de nœuds : PD-codes, mouvements de Reidemeister, tricolorabilité de Fox, diagrammes bien formés - companion `knot_lean` (transfer forward #3000 sorry-free + backward #3124 partiel) | 60 min |
| KNOTS-03 | [../../SciencesCalcul/Mathematiques/Noeuds/KNOTS-03-Companion-Formel-Lean-Python](../../SciencesCalcul/Mathematiques/Noeuds/KNOTS-03-Companion-Formel-Lean-Python.ipynb) | Companion formel du lake `knot_lean` en kernel python3 (kernel lean4-wsl gelé #11874) : les modules que Lean-17 ne cite pas (Basic, Invariant, Reidemeister) interrogés par leurs déclarations réelles, murs nommés R2/R3, sorries réels (14) vs prose, miroir i18n byte-identique attesté par l'instrument canonique | 40 min |

### Annexe méthodologique : bornes de concentration et inférence bayésienne (détection MIMO)

| # | Notebook | Contenu | Durée |
|---|----------|---------|-------|
| 19 | [Lean-19-Detection-MIMO-Index-Python](Lean-19-Detection-MIMO-Index-Python.ipynb) · [jumeau C#](Lean-19-Detection-MIMO-Index-CSharp.ipynb) · [jumeau Rust](Lean-19-Detection-MIMO-Index-Rust.ipynb) | Banc d'essai Hoeffding pour la détection MIMO : vérification empirique de la loi de Bernoulli composée (p_hat ≈ p) sur 20 instances BSC, rapport écart/borne Hoeffding 0.016 à 0.698 (20/20 = 100 % des instances sous la borne) — étalon de référence pour la sous-série MIMO qui consumera Lean-19 comme baseline — kernel `python3`, 3 exercices | 20 min |
| 19b | [Lean-19b-Borne-Chernoff-Python](../../SciencesCalcul/Mathematiques/Analyse/Lean-19b-Borne-Chernoff-Python.ipynb) · [jumeau C#](../../SciencesCalcul/Mathematiques/Analyse/Lean-19b-Borne-Chernoff-CSharp.ipynb) · [jumeau Rust](../../SciencesCalcul/Mathematiques/Analyse/Lean-19b-Borne-Chernoff-Rust.ipynb) | Borne de Chernoff pour le BSC : dérivation depuis la fonction génératrice des moments exacte de la Bernoulli, puis comparaison des trois bornes (Hoeffding / Chernoff / Bernstein) sur les mêmes 20 instances — Chernoff domine Hoeffding sur 19/20 instances (égalité numérique à p = 0.50), le gain croissant quand `p` s'éloigne de 1/2 — kernel `python3` (descendu en sous-série [ANALYSE](../../SciencesCalcul/Mathematiques/Analyse/README.md)) | 25 min |
| 19c | [Lean-19c-Borne-Bernstein-Python](../../SciencesCalcul/Mathematiques/Analyse/Lean-19c-Borne-Bernstein-Python.ipynb) · [version C#](../../SciencesCalcul/Mathematiques/Analyse/Lean-19c-Borne-Bernstein-CSharp.ipynb) · [jumeau Rust](../../SciencesCalcul/Mathematiques/Analyse/Lean-19c-Borne-Bernstein-Rust.ipynb) | Borne de Bernstein pour le BSC : borne en `mu`/`sigma^2` sans fonction génératrice, tableau des ratios par instance et lecture par régime de `p` — les trois bornes y sont calculées et confrontées à la fréquence observée — kernel `python3` (descendu en sous-série [ANALYSE](../../SciencesCalcul/Mathematiques/Analyse/README.md)) | 25 min |
| 19d | [Lean-19d-Inference-Bayesian-Beta-Binomial-Python](Lean-19d-Inference-Bayesian-Beta-Binomial-Python.ipynb) · [jumeau C#](Lean-19d-Inference-Bayesian-Beta-Binomial-CSharp.ipynb) | Inférence bayésienne Beta-Binomial : posterior conjugué, intervalle de crédibilité HDI, confrontation aux bornes fréquentistes sur les mêmes 20 instances — le HDI reste plus étroit que Hoeffding à tout `N`, l'écart ne se refermant pas avec la taille d'échantillon — kernel `python3` | 25 min |

### Partie 6 : Recherche pondérée et optimalité (A*)

| # | Notebook | Contenu | Durée |
|---|----------|---------|-------|
| 18 | [Search-03e-AStar-Optimality-Lean-Python](../../Search/Part1-Foundations/InformedSearch/Search-03e-AStar-Optimality-Lean-Python.ipynb) | Optimalité de A* sous heuristique admissible : graphe pondéré ℝ≥0 et coût additif `pathCost`, prédicats `Admissible`/`Consistent`, théorème phare `admissible_le_suffix_cost` (borne en f), téléscopage `consistent_implies_path_bound` + monotonie de f - companion `search_lean` (lake `Search/`, 0 sorry, registre #3801 prong B) | 35 min |

### Partie 7 : Digestions de résultats profonds et companions (Sendov, Tao, PFR, MIMO, Galois, ERC-20, calibration, décision, Hopf S⁶, Hecke, groupes formels, Euler et Navier–Stokes, Geometry)

| # | Notebook | Contenu | Durée |
|---|----------|---------|-------|
| 20 | [Lean-20-Capstone-Digestions-Tao-Python](../../SciencesCalcul/Mathematiques/Analyse/Lean-20-Capstone-Digestions-Tao-Python.ipynb) · [jumeau C#](../../SciencesCalcul/Mathematiques/Analyse/Lean-20-Capstone-Digestions-Tao-CSharp.ipynb) · [jumeau Rust](../../SciencesCalcul/Mathematiques/Analyse/Lean-20-Capstone-Digestions-Tao-Rust.ipynb) | **Capstone (escalier)** vers la sous-série [ANALYSE](../../SciencesCalcul/Mathematiques/Analyse/README.md), qui digère le travail formel de T. Tao : les gestes de la digestion (lire, raconter, extraire, admettre), la table de routage des quatre carnets et de leurs lacs (`teorth/sendov`, `teorth/analysis`, `teorth/pfr`), la marche montée à la main (règle de chaîne et distance de Ruzsa sur F₂³, le signal « compression ⇒ structure » de PFR), et la surface de la sous-série mesurée plutôt que déclarée — kernel `python3`, 3 exercices | 25 min |
| ANALYSE-01 | [ANALYSE-01-Sendov-Lean-Python](../../SciencesCalcul/Mathematiques/Analyse/ANALYSE-01-Sendov-Lean-Python.ipynb) | Ouverture de la sous-série [ANALYSE](../../SciencesCalcul/Mathematiques/Analyse/README.md) (dossier `Analyse/`) — la conjecture de Sendov (preuve L. Mazur 2026, digestion et formalisation T. Tao) : pour un polynôme dont tous les zéros sont dans le disque unité, chaque zéro a un point critique à distance ≤ 1 — énoncé, illustrations numériques des cas, contexte de la preuve | 45 min |
| ANALYSE-02 | [ANALYSE-02-Tao-Lean-Python](../../SciencesCalcul/Mathematiques/Analyse/ANALYSE-02-Tao-Lean-Python.ipynb) | Le manuel *Analysis I* de T. Tao en lac Lean 4 (`teorth/analysis`) : architecture du lac, philosophie d'auto-contenance vs Mathlib, cinq lemmes emblématiques parmi 44k LOC, méta-récit single-agent vs cluster distribué | 40 min |
| ANALYSE-03 | [ANALYSE-03-PFR-Lean](../../SciencesCalcul/Mathematiques/Analyse/ANALYSE-03-PFR-Lean.ipynb) | La conjecture PFR (polynomial Freiman–Ruzsa, ZMod 2) : méthode entropique de la preuve `teorth/pfr` — énoncé combinatoire, illustrations cosets dans F₂³, `#check` réels et axiomes du lac compilé | 45 min |
| ANALYSE-04 | [ANALYSE-04-PFR-Primitives-Python](../../SciencesCalcul/Mathematiques/Analyse/ANALYSE-04-PFR-Primitives-Python.ipynb) | Trois primitives de PFR, et l'endroit exact où elles cessent de valoir — companion de digestion de ANALYSE-03 : ce qui se transporte hors du cadre d'origine (#12214) | 30 min |
| ANALYSE-05 | [ANALYSE-05-KLS-Lean-Python](../../SciencesCalcul/Mathematiques/Analyse/ANALYSE-05-KLS-Lean-Python.ipynb) | La conjecture KLS démontrée (Bizeul–Klartag–Lehec 2026) : énoncé, chaîne de la preuve en cinq maillons, lac local `kls_lean` (six définitions, deux théorèmes prouvés, 0 sorry, axiomes vérifiés), thin-shell en Monte-Carlo avec saturation exacte à 8n par l'exponentielle produit, banc 1-lipschitzien minorant `poincareConstant` (#19729) | 45 min |
| ANALYSE-09 | [ANALYSE-09-Tuilage-Aperiodique-Python](../../SciencesCalcul/Mathematiques/Analyse/ANALYSE-09-Tuilage-Aperiodique-Python.ipynb) (+ [jumeau _en](../../SciencesCalcul/Mathematiques/Analyse/ANALYSE-09-Tuilage-Aperiodique-Python_en.ipynb)) | Contre-exemple au pavage périodique en dimension 3 (famille 155 du corpus openai/math) : un carreau fini de ℤ³ qui pave par translations sans **aucun** pavage totalement périodique — définitions (tuile, couverture exacte, rang du groupe de périodes), moteur borné exact-cover ancré sur la sémantique de `sudoku_lean`, quatre expériences mesurées dont deux pièges de fenêtre (rang mesuré 0 ou 2 pour des tuiles prouvées périodiques) et un théorème de non-pavage (prisme en L) | 30 min |
| MIMO-01 | [MIMO-01-Descente-Budget-Lean-Python](../../SciencesCalcul/Informatique/InformationTheory/MIMO-01-Descente-Budget-Lean-Python.ipynb) | Le budget de descente : quand la décroissance borne le nombre de flips — l'analyse qui fonde le seuil 2·log N de la détection MIMO (#12219) | 35 min |
| MIMO-02 | [MIMO-02-Detection-Flips-Lean-Python](../../SciencesCalcul/Informatique/InformationTheory/MIMO-02-Detection-Flips-Lean-Python.ipynb) | Détection MIMO par flips de coordonnées (Papailiopoulos 2026) : le seuil 2·log N — descente simulée et comptage de flips, probabilité d'échappement du bruit (Monte-Carlo vs `e^{−np}`), `#check` réels des quatre phases et du converse complet `ml_error_prob_ge_threshold` (P(erreur ML) ≥ 1 − e^{−(2·log N − log log N)}) du companion `mimo_lean` (sorry-free, lake externe SLT pour Hanson–Wright) | 45 min |
| MIMO-03 | [MIMO-03-Converse-Native-Lean](../../SciencesCalcul/Informatique/InformationTheory/MIMO-03-Converse-Native-Lean.ipynb) | Compagnon **natif** (kernel `lean4-wsl`) du lac `mimo_lean` : le lac importé et exécuté dans un kernel Lean 4 réel — la frontière SLT exhibée par `#check` (ce qui est prouvé vs emprunté à `YuanheZ/lean-stat-learning-theory`), les six déclarations de `NormTails` (concentration de Lipschitz gaussienne), les seize briques du converse Hanson–Wright (dont `hanson_wright_noise` et la queue chi-carré `chisq_norm_concentration`), les treize du pont ML (`Bridge`), `#print axioms` sur les théorèmes clés — uniquement les axiomes standards, zéro `sorry` | 40 min |
| MIMO-04 | [MIMO-04-Capstone-Digestion-Python](../../SciencesCalcul/Informatique/InformationTheory/MIMO-04-Capstone-Digestion-Python.ipynb) · [jumeau C#](../../SciencesCalcul/Informatique/InformationTheory/MIMO-04-Capstone-Digestion-CSharp.ipynb) | **Capstone** de la sous-série [MIMO](../../SciencesCalcul/Informatique/InformationTheory/README.md), et sa sortie : les énoncés du lac exécutés à la main sur une instance réelle — les cinq faits de `Descent.lean` vérifiés un par un (le coût **entier** est ce qui rend `run_length_le_cost` vraie), le témoin d'échec `DescentFailure` exhibé sur un canal identité sans bruit (la règle stricte n'accepte aucun flip, la règle relâchée cycle de période 2), la borne de queue de `NormTails` vérifiée par Monte-Carlo sur douze couples `(M, t)`, le seuil `√(2·log(2N/ε))` dérivé du union bound, et la **surface du lac recomptée depuis les sources** — où l'organe canonique rend `56` là où les sources en portent `57`, son motif de nom s'arrêtant au premier caractère grec — kernel `python3`, 3 exercices | 35 min |
| GALOIS-03 | [GALOIS-03-Probleme-Inverse-M23-Python](../../SciencesCalcul/Mathematiques/Galois/GALOIS-03-Probleme-Inverse-M23-Python.ipynb) | Le problème inverse de Galois refermé (arXiv:2608.08538, 9 août 2026) : M₂₃ prouvé simple d'ordre 10 200 960 **à l'écran** (`card_M23`/`simple_M23` exécutés, `#print axioms` = liste blanche), design de Witt S(4,7,23) vérifié des deux côtés (253 heptades), polynôme f₁ de degré 23 manipulé pour de vrai (empreinte, irréductibilité, discriminant 383 chiffres, Frobenius mod p) — les deux énoncés distingués : prouvé vs cité | 45 min |
| 23 | [VERIF-02-ERC20-Invariant-Lean-Python](../../SciencesCalcul/Informatique/Verification/VERIF-02-ERC20-Invariant-Lean-Python.ipynb) | L'invariant de conservation d'un jeton ERC-20 (`Σ balances = totalSupply`) : traces jouets en Python, lectures statiques des 17 déclarations du lake `erc20_lean`, propreté axiomatique par absence de `sorry`, Monte-Carlo sur la tolérance numérique (#11710) | 40 min |
| 23b | [VERIF-03-ERC20-Invariant-Lean](../../SciencesCalcul/Informatique/Verification/VERIF-03-ERC20-Invariant-Lean.ipynb) | Compagnon **natif** (kernel `lean4-wsl`) du lake `erc20_lean` : les 17 déclarations **résolues par le kernel** (`#check`), l'invariant et les transitions `mint`/`burn`/`transfer` **évalués** sur un état concret (`by decide`), `#print axioms` natif sur les 5 théorèmes phares, la pyramide op → trace `Reachable` → invariant type-checkée avec ses gardes (#11721) | 30 min |
| 24 | [VERIF-04-Calibration-Lean](../../SciencesCalcul/Informatique/Verification/VERIF-04-Calibration-Lean.ipynb) | Compagnon **natif** (kernel `lean4-wsl`) du lake `calibration_lean` : les cibles de calibration du prouveur multi-agents (P1-P5) importées et exécutées — chaque définition/théorème interrogé par `#check`/`#eval`/`#print axioms`, sorties du compilateur Lean | 35 min |
| 24b | [VERIF-01-Confiance-Preuves-Lean](../../SciencesCalcul/Informatique/Verification/VERIF-01-Confiance-Preuves-Lean.ipynb) | Compagnon **natif** (kernel `lean4-wsl`, lake `mathlib_examples`) sur la fiabilité d'un certificat formel, piste Dougherty/von Hippel 2026 (*Lies, Damned Lies, and Proofs* — « ce qui rend une preuve formelle fiable ») : mis-définition rendant la preuve trivialement vraie (`DivPar` → `True` vs la vraie divisibilité avec témoin), axiomes de secours mesurés par `#print axioms` (`sorryAx` transitif, `native_decide`, `Classical.choice` whitelisté par nom), implosion depuis `False` (0 axiome), et orthogonalité certificat-vs-headline (mêmes axiomes, fidélités opposées) — cellules code exécutées sans erreur, 3 exercices | 30 min |
| 25 | [VERIF-05-Coherence-et-Temoin-Python](../../SciencesCalcul/Informatique/Verification/VERIF-05-Coherence-et-Temoin-Python.ipynb) | Cohérence de de Finetti et témoin (Dutch book) : miroir Python **exact** (`fractions.Fraction`) du lake `decision_theory_lean` — un livret (+1,+1,−1,−1) encaisse l'écart d'inclusion-exclusion uniformément dans les 4 états, balayage borné exhaustif (390 625 combinaisons) qui certifie l'absence de livre sur le système réparé, stabilité affine vNM mesurée (0 divergence pour 3u+2 contre 124 pour u² sur les 2145 paires de 66 loteries du simplexe) | 40 min |
| 26 | [Lean-26-Munkres-Tribute-Lean](Lean-26-Munkres-Tribute-Lean.ipynb) | Hommage à James R. Munkres (1930-2026), le cours 18.901 dans Mathlib en kernel **natif** `lean4-wsl`, exécuté sur le lake `mathlib_examples` (environnement d'exécution Mathlib, cf. [`mathlib_examples/`](mathlib_examples/)) : les cinq chapitres du manuel *Topology* — axiomes (`IsOpen`), adhérence/intérieur (`nhds`, dualités §17 ex. 6), continuité (`continuous_def` = Munkres §18.1), T2/compacité, connexité — chaque notion interrogée par `#check`/`example`/`#print axioms` (0 axiome), 3 exercices `sorry` | 30 min |
| 27 | [Lean-27-EdgeColoring-Tutte-Lean](Lean-27-EdgeColoring-Tutte-Lean.ipynb) | Compagnon **natif** (kernel `lean4-wsl`) du notebook [Frontieres-01](../../Search/Part5-Frontieres/Frontieres-01-EdgeColoring-Tutte-Python.ipynb) (théorème apex arXiv 2608.22870, #13031) : définitions `IsCubic`/`Edge3Colorable`/`IsApexRelativeTo` posées sur `SimpleGraph` (absentes de Mathlib, vérifié), Petersen = Kneser KG(5,2) via `SimpleGraph.mk'` — 10 sommets, 15 arêtes, cubique prouvés par `decide`, backtracking `#eval` qui certifie l'absence de toute 3-coloration d'arêtes (`0`) avec contrôle positif K4 (`6`), ancrage `SimpleGraph.tutte` | 35 min |
| 28 | [Lean-28-Complex-Structure-S6-Python](Lean-28-Complex-Structure-S6-Python.ipynb) | Le problème de Hopf résolu : une structure complexe intégrable sur S⁶ (énoncé `Mathoverflow1973` de Formal Conjectures) — digestion du fil constructif (triangle (3,4,∞), accouplement de Shioda ⟨P,P⟩=1/6 calculé, transformations logarithmiques 3 et 4, remplissage de Mumford dP₆, reconnaissance Hurewicz→Smale→Kervaire–Milnor) avec deux invariants **calculés** (\|π₁\| = \|4m+3n\| par forme normale de Smith, χ = 2), reproduction **réelle** du dépôt piné `plby/HopfProblem` via `hopf_s6_reproduction.py` (248 818 lignes compilées en 1154 s, 0 sorry/0 axiom, comparator double kernel Lean+nanoda : *« Your solution is okay! »*, axiomes [propext, Classical.choice, Quot.sound]) et attribution différenciée (manuscrit écrit par Claude/communiqué par Alpöge, exposition Engel avec caveat, code Lean majoritairement Codex) | 45 min |
| LANG-06 | [06-operateurs-de-hecke-natif](../../SciencesCalcul/Mathematiques/Langlands/06-operateurs-de-hecke-natif.ipynb) (descendu en sous-série [Langlands](../../SciencesCalcul/Mathematiques/Langlands/README.md) ; ex-Lean-29, le numéro 29 revenant au capstone Langlands) | Compagnon **natif** (kernel `lean4-wsl`) du lake [`hecke_lean`](../../SciencesCalcul/Mathematiques/Langlands/hecke_lean/) (port pédagogique de `anthropics/fermats-last-theorem`, Apache-2.0, toolchain pinée `leanprover/lean4:v4.33.0`, descendu avec la sous-série) : les opérateurs de Hecke T_p et U_p sur le demi-plan supérieur — représentants γ_{p,j} et partie diagonale, action de slash et ses deux comportements opposés, formule des coefficients a(np) + p^{k−1}·a(n/p) portée par `coeffHeckeT` — chaque déclaration interrogée par `#check`/`#print axioms` exécutés in-kernel (0 erreur), 3 exercices | 40 min |
| GROTH-06 | [Grothendieck/GROTH-06-FormalGroups-Lean](../../SciencesCalcul/Mathematiques/Grothendieck/GROTH-06-FormalGroups-Lean.ipynb) | Compagnon **natif** (kernel `lean4-wsl`) du lake `formal_groups_lean` (port de `anthropics/fermats-last-theorem`, Apache-2.0, toolchain pinée `leanprover/lean4:v4.33.0`, descendu avec la sous-série) : les groupes formels multivariés à travers les quatre modules `Basic`/`Hom`/`Additive`/`Iterates` — structure `MvFormalGroup` (neutre, partie linéaire, associativité), commutativité et substitution sûre, morphismes `Hom` et changement d'anneau, loi additive `addMv`, itérés `nthSeries`/`linearPart`/`FiniteHeight` — `#check`/`#print axioms` exécutés in-kernel (0 erreur), 3 exercices — descendu de la racine (ancien Lean-30) | 40 min |
| 31 | [ANALYSE-14-Euler-Navier-Stokes-Python](../../SciencesCalcul/Mathematiques/Analyse/ANALYSE-14-Euler-Navier-Stokes-Python.ipynb) (descendu en sous-série [ANALYSE](../../SciencesCalcul/Mathematiques/Analyse/README.md)) | Reproduction pinée de `openai/NavierStokesAndEuler` : gates Euler et Navier–Stokes séparés, acceptation par le noyau Lean standard et `nanoda_lib`, confinement `landrun` vérifié fonctionnellement, onze sondes axiomatiques et quatre signatures de placeholders contrôlées exactement ; exposition distincte des chaînes Euler/BKM et des options (C)/(D), puis re-dérivation fail-closed des huit termes du verdict. **Enrichi** : chronologie sourcée de la lignée et de la course (Córdoba–Martínez-Zoroa → Buckmaster–Alpöge → OpenAI, les deux récits du 6 septembre, réponses EMS/Clay/AMS/Tao, lecture à la lumière de la Déclaration de Leiden) et **GIFs animés** de l'écoulement (vortex 3D « spaghetti » orange/teal, plan méridien en vecteurs colorés à norme fixée, cascade infinie de couches Córdoba–Martínez-Zoroa, annulation fine des termes reliée au critère BKM), inspirés de l'exploration Wolfram Community citée et au-delà — kernel `python3`, cellules code exécutées sans erreur (compte au catalogue `COURSE_CATALOG.generated.json`, champ `resource_cost.execution.cells_code`), 3 exercices | 60 min |
| 33 | [Lean-33-Distribution-Spaces-Lean](../../SciencesCalcul/Mathematiques/Analyse/Lean-33-Distribution-Spaces-Lean.ipynb) | Compagnon **natif** (kernel `lean4-wsl`) du lake `calibration_lean` : le module `Calibration.Distribution` est importé et interrogé par `#check`/`#print axioms` — espaces de Schwartz, décroissance de toutes les dérivées mesurée par une famille de seminormes | 35 min |
| 34 | [VERIF-06-Calculabilite-et-Limites-Lean-Python](../../SciencesCalcul/Informatique/Verification/VERIF-06-Calculabilite-et-Limites-Lean-Python.ipynb) | Calculabilité, diagonalisation et limites — témoins exécutables (diagonale de l'arrêt bornée, point fixe diagonal sur chaînes) puis certification au noyau via le lake `formal_logic_lean` (Foundation piné `81810b9f` + ProvabilityLogic `01628c51`, `CONSUMER_PINNÉ`) : Church (`undecidability_first_order_logic`), arrêt→incomplétude (`incomplete_of_halting_problem`), Gödel I/II, Rosser, Tarski (`undefinability_of_truth`) et Löb — 4 énoncés soigneusement séparés, `#check`/`#print axioms` audités — kernel `python3`, cellules code exécutées sans erreur (compte au catalogue `COURSE_CATALOG.generated.json`, champ `resource_cost.execution.cells_code`), 3 exercices | 45 min |
| 34b | [VERIF-07-FairBot-Loeb-Lean-Python](../../SciencesCalcul/Informatique/Verification/VERIF-07-FairBot-Loeb-Lean-Python.ipynb) | Approfondissement de Lean-34 : FairBot et le théorème de Löb appliqués au dilemme du prisonnier en un coup (Barasz et al. 2014), sur trois niveaux — témoin syntaxique de GameTheory-06e, interface modale L2 où Löb est postulé, module L3 `FormalLogic.FairBotLoeb` où Löb est un théorème de FFL. Cadres de Kripke montrant que Löb, et non D1-D3, fixe l'issue ; coopération avec soi et entre deux FairBots distincts, inexploitabilité, défection vraie mais non prouvable contre DefectBot, auditées par `#check`/`#print axioms` ; évaluateur modal GL des seize duels confronté aux théorèmes — kernel `python3`, cellules code exécutées sans erreur (compte au catalogue `COURSE_CATALOG.generated.json`, champ `resource_cost.execution.cells_code`), 3 exercices | 60 min |
| 36 | [Lean-36-Structures-Finies-MUH-Lean](Lean-36-Structures-Finies-MUH-Lean.ipynb) | Compagnon **natif** (kernel `lean4-wsl`) du lake `tegmark_muh_lean` (Annexe A de Tegmark 2007, [arXiv:0704.0646](https://arxiv.org/abs/0704.0646), **sans dépendance Mathlib**) : la définition d'une structure finie importée et exécutée in-kernel — `Structure`/`Rel`/`RelSig` et le **produit dépendant** qui type la table de valeurs, l'encodage §c et la complexité §d évalués (`[1, 3]`, `H = 3`), les exemples du papier rendus en clair (table de C₃ complète `[[0,1,2],[1,2,0],[2,0,1]]` et sa diagonale `[0,2,1]`, C₂, NAND `[[1,1],[1,0]]`), puis `Aut(S)` fermé sous composition (`autId`/`autComp`, `#print axioms` = 0 axiome) ; **la frontière est exhibée par sa sortie** — `decideEq C₃ C₂` rend `true` alors que les structures diffèrent de cardinal, le module livrant un squelette énumératif **déclaré** et non l'algorithme halting du §1 ; 1 exemple résolu exécuté (le décideur binaire `sameBinaryTable`, `false` sur C₂ vs NAND là où le squelette déclaratif rendait `true`) + 3 exercices vérifiables au noyau (soundness du décideur, automorphisme de C₃, NAND = ¬) | 40 min |

| # | Notebook | Contenu | Durée |
|---|----------|---------|-------|
| 37 | [Lean-37-Capstone-Serre100-Python](Lean-37-Capstone-Serre100-Python.ipynb) | **Capstone (escalier)** vers la sous-série [Serre 100](../../SciencesCalcul/Mathematiques/Serre100/README.md) — née du centenaire de Jean-Pierre Serre : le geste de *distillation* (un énoncé de Serre rendu calculable) et son diptyque **mesure** (carnet, kernel `python3`) / **preuve** (lake [`serre100_lean/`](../../SciencesCalcul/Mathematiques/Serre100/serre100_lean/), kernel `lean4-wsl`) ; table de routage des huit carnets, citation du lake par ses déclarations réelles (cinq modules FR + miroirs `_en` : `trace_eg_moins_somme_caractere`, `ombreZeta_eq_zero`, `round_trip_domain`, `orthogonaliteLignesS3`, `member_iff_outer`…), et **surface de la sous-série mesurée** plutôt que déclarée — kernel `python3`, exécuté sans erreur, 3 exercices | 20 min |
| 38 | [Lean-38-Capstone-Geometry-Lean-Python](../../SciencesCalcul/Mathematiques/Geometry/Lean-38-Capstone-Geometry-Lean-Python.ipynb) · [jumeau C#](../../SciencesCalcul/Mathematiques/Geometry/Lean-38-Capstone-Geometry-Lean-CSharp.ipynb) | **Capstone (escalier)** vers la sous-série [Geometry](../../SciencesCalcul/Mathematiques/Geometry/README.md) : le fil rouge du milieu de l'hypoténuse monté par cinq marches de garantie croissante — figure numérique, identité symbolique `sympy`, témoin négatif (triangle non rectangle), lecture du lake companion [`geometry_lean/`](../../SciencesCalcul/Mathematiques/Geometry/geometry_lean/) comme un consommateur (fichier réel, pas une copie), audit des axiomes interdits (`sorry`, `native_decide` : 0) — que garantit « prouvé par Gröbner » ? Kernel `python3`, exécuté sans erreur, 3 exercices | 15 min |
| 39 | [Lean-39-Capstone-GOL-Python](Lean-39-Capstone-GOL-Python.ipynb) | **Capstone (escalier)** vers la sous-série [GOL](../../SciencesCalcul/Informatique/Automata/README.md) : l'échelle des témoins du Jeu de la Vie — règle, mémoire (canons), calcul (translateur, Hashlife) — survolée en une marche ; **surface de la sous-série mesurée** plutôt que déclarée : 10 carnets, 3 kernels (les quatre `lean4-wsl` sans importation Python — leurs cellules illisibles par `ast` sont du Lean —, deux `python3-lean`, quatre `python3`), lake [`conway_lean/`](../../SciencesCalcul/Informatique/Automata/conway_lean/) lu par ses fichiers réels (modules `.lean` FR et miroirs `_en` dans `Conway/Life/`, moteur [`scripts/hashlife.py`](../../SciencesCalcul/Informatique/Automata/conway_lean/scripts/hashlife.py), patterns RLE dont `gemini.rle`) ; 3 exercices sur le moteur du lake (périodes, canon Gosper, concordance du README) | 15 min |
| 29 | [Lean-29-Capstone-Langlands-Python](Lean-29-Capstone-Langlands-Python.ipynb) · [Rust](Lean-29-Capstone-Langlands-Rust.ipynb) · [C#](Lean-29-Capstone-Langlands-CSharp.ipynb) | **Capstone (escalier)** vers la sous-série [Langlands](../../SciencesCalcul/Mathematiques/Langlands/README.md) : la relation de Hecke sur les coefficients de Δ montée par six marches de garantie croissante — table de Ramanujan exacte par convolution entière (13 valeurs publiées, concordance 13/13), identité τ(pn) + p¹¹τ(n/p) = τ(p)τ(n) vérifiée sur 9 cas (p = 2, 3, 5), témoin négatif (la suite perturbée τ+n la viole 9 fois sur 9), lecture du lac [`hecke_lean`](../../SciencesCalcul/Mathematiques/Langlands/hecke_lean/) comme un consommateur (définition `coeffHeckeT`, preuve de `coeffHeckeT_of_dvd`, audit `sorry`/`native_decide` : 0), et le pont Moonshine (j = E₄³/Δ recalculé, 196884 = 1 + 196883) — kernel `python3`, exécuté sans erreur, 3 exercices | 25 min |
| 21 | [Lean-21-Capstone-MIMO-Python](Lean-21-Capstone-MIMO-Python.ipynb) | **Capstone (escalier)** vers la sous-série [MIMO](../../SciencesCalcul/Informatique/InformationTheory/README.md) : la détection MIMO par flips de coordonnées, le budget de descente et sa digestion — table de routage des quatre carnets (MIMO-01 à MIMO-04), citation du lac [`mimo_lean/`](../../SciencesCalcul/Informatique/InformationTheory/mimo_lean/README.md) par ses modules réels (`Descent`, `Objective`, `Lmmse`, `Converse`, `Bridge`, `NormTails` + miroirs `_en`, baseline 0 sorry en code-only mesurée par l'organe canonique `count_code_sorry.py` — champ `distinct_code_sorry`), prérequis d'entrée (Lean 1-6 pour le formel, NumPy seul pour la digestion), **surface de la sous-série mesurée plutôt que déclarée** — kernel `python3`, exécuté sans erreur, 3 exercices | 25 min |
| 42 | [Lean-42-Poincare-Conjecture-Python](Lean-42-Poincare-Conjecture-Python.ipynb) | **Pli 2 de l'EPIC #18205** (origami géométrie différentielle) : la conjecture de Poincaré lue comme un problème de **taille de preuve** — le module de l'énoncé tient en quelques lignes et sa preuve en une poignée de tactiques, mais la clôture de l'énoncé mobilise la quasi-totalité du paquet amont `qinz1yang/differential-geometry` v0.1.3 (Apache-2.0) ; le graphe d'imports est **construit** par le carnet (parcours en largeur sur les lignes `import`), jamais recopié, et chaque compte de la prose vient de ses sorties ; les trois temps de la preuve sont exposés séparément — Moise qui ouvre la porte lisse (`exists_isManifold_three`), le flot de Ricci avec chirurgie qui rend un **difféomorphisme** (`smoothPoincareConjecture_holds`, plus fort que l'énoncé topologique), `toHomeomorph` qui revient au topologique — puis les trois maillons et les modules pivots sont mesurés chacun pour soi ; témoin de visite FR/EN [`PoincareChain.lean`](differential_poincare_lean/PoincareChain.lean) dans le lake d'enveloppe, note de conception [`docs/lean/origami-pli2-note-conception.md`](../../../docs/lean/origami-pli2-note-conception.md) — kernel `python3`, toutes les cellules code exécutées sans erreur, 3 exercices | 30 min |
| 44 | [Lean-44-Trace-Frobenius-1728-Lean](Lean-44-Trace-Frobenius-1728-Lean.ipynb) | **Premier consommateur d'un module du lake [`mathlib_examples/`](mathlib_examples/README.md)** — `import MathLibExamples.CartierMillerTrace` : la trace de Frobenius de `y² = x³ + x`, construite sur `WeierstrassCurve.Affine.Point` de Mathlib (point à l'infini compris), `Δ = -64` établi puis audité sans `sorryAx`, comptage par le noyau (79 points affines, 80 avec l'infini, `a_97 = 18`), identité `a_p = -∑ x, χ (x³ + x)` évaluée (`-18`) et cas supersingulier `p ≡ 3 (mod 4)` illustré avec témoin négatif `p = 13` (`-6`), exemple `p = 97` du manuscrit tranché sur le jumeau calculable `oracle97` (`a_24 ≡ 79`, `C(48,24) ≡ 18`), et frontière nommée (multiplication complexe absente de Mathlib) — kernel `lean4-wsl`, exécuté sans erreur, 2 exercices | 45 min |
| 45 | [Lean-45-Specification-Executable-Interpreteur-Certifie-Lean-Python](Lean-45-Specification-Executable-Interpreteur-Certifie-Lean-Python.ipynb) | La spécification exécutable d'un sous-ensemble de Python et sa copie **générée** : `PySem.Stmt.exec` (interpréteur à carburant sur `skip`/`assign`/`seq`/`ite`/`loop`) et `PLV.Stmt.exec`, copie obtenue par substitution de nom, **égales par preuve** — `PLV_eq_PySem` par induction sur le carburant (`rfl` refusé, `Type mismatch`), un témoin `by decide` certifiant la divergence d'une optimisation fautive (`PLVBad`, condition du `ite` ignorée) que le noyau refuse de certifier (`Not a definitional equality`), et un test différentiel contre CPython (24 programmes, 0 écart) qui **borne** l'hypothèse A-Py — périmètre écrit noir sur blanc (pas de fonctions, pas de flottants, `Nat` saturant, `while` borné par le carburant) ; kernel `python3-lean`, exécuté sans erreur, 3 exercices | 30 min |
| 46 | [VERIF-10-Conjecture-De-Vaught-Python](../../SciencesCalcul/Informatique/Verification/VERIF-10-Conjecture-De-Vaught-Python.ipynb) · [jumeau Rust](../../SciencesCalcul/Informatique/Verification/VERIF-10-Conjecture-De-Vaught-Rust.ipynb) | La conjecture de Vaught (1961) et ses deux formulations — ensemble parfait contre cardinal, distinguées avant tout résultat : le contre-exemple de la chaîne AFK (`L_{ω₁,ω}`) et son transfert au premier ordre par la note Hexagon, la phrase du README de MatthewHT sur l'absence d'hypothèse sur le continu, le théorème de Morley (exactement ℵ₁ modèles pour tout contre-exemple) et son rôle, le statut de chaque maillon (préprint, dépôts Lean, note, page OLP qualifiée d'annuaire) et les limites déclarées par les dépôts (Comparator, licences) — kernel `python3`, exécuté sans erreur, 3 exercices | 45 min |
| 47 | [Lean-47-Ultrafiltres-Tao-Sheydvasser-Python](Lean-47-Ultrafiltres-Tao-Sheydvasser-Python.ipynb) · [jumeau Rust](Lean-47-Ultrafiltres-Tao-Sheydvasser-Rust.ipynb) · [jumeau C#](Lean-47-Ultrafiltres-Tao-Sheydvasser-CSharp.ipynb) | Les ultrafiltres lus dans deux exposés archivés — le billet de T. Tao (2007) et la page de S. Sheydvasser (2026) — puis confrontés à l'API de Mathlib. Ce qui se **calcule** : les filtres d'un poset fini énumérés (12 sur les diviseurs de 60, dont 3 ultrafiltres, tous principaux), l'emboîtement des filtres `2^n Z` de la topologie 2-adique, la chaîne des extensions du filtre cofini sur des ensembles périodiques (ce que chaque filtre décide, ce qu'il laisse indécis), la suite alternée et ses `q`-limites, la dictature sur un électoral de trois votants ; ce qui se **lit** dans les sources : les quatre lois de la p-limite et l'invariance par translation que Tao abandonne, le prolongement non constructif de tout filtre en un ultrafiltre et ce que ZF laisse ouvert, les noms réels de Mathlib (`Ultrafilter.exists_le`, `Ultrafilter.of`, `Filter.cofinite`, théorème de Łoś), la faisabilité d'un carnet compagnon et la cartographie du dépôt ; kernel `python3`, exécuté sans erreur, 3 exercices | 90 min |
| 48 | [Lean-48-MORPH-Compilateur-De-Proofs-Lean-Python](Lean-48-MORPH-Compilateur-De-Proofs-Lean-Python.ipynb) | MORPH lu de bout en bout : compilation d'un proof-sketch, vérification par le noyau Lean, décompilation déterministe et aller-retour ; un contre-exemple à l'inférence et des benchmarks recalculés depuis les lignes brutes, avec conclusions limitées par la taille de l'échantillon — kernel `python3`, exécution complète sans erreur, 3 exercices | 60 min |
| 49 | [VERIF-09-Compacite-Premier-Ordre-Python](../../SciencesCalcul/Informatique/Verification/VERIF-09-Compacite-Premier-Ordre-Python.ipynb) | Compacité du premier ordre (Sheydvasser 2026) : coloration de graphes et `T > n`, puis trois théorèmes prouvés dans le lake `compactness_lean` (désormais sous `Verification/`, avec le carnet) (ensembles finis satisfiables, pas de modèle fini pour toutes les bornes, modèle infini) avec audit d'axiomes — kernel `python3`, exécution complète sans erreur, 3 exercices | 45 min |

La sous-série **[Riemann 200](../../SciencesCalcul/Mathematiques/Riemann200/README.md)** (bicentenaire de Bernhard Riemann) s'ouvre par cette marche, sans escalier dédié pour l'instant : chaque texte fondateur y devient une **distillation calculée** — l'énoncé mesuré dans une sortie, démontrable en Lean quand Mathlib le permet, exerçable. Le versant preuves vit dans le lake compagnon [`riemann200_lean/`](../../SciencesCalcul/Mathematiques/Riemann200/riemann200_lean/) — le pôle en s = 1 et la divergence des inverses des premiers dans [`Memoire1859.lean`](../../SciencesCalcul/Mathematiques/Riemann200/riemann200_lean/Riemann200/Memoire1859.lean), la forme ε du liminf dans [`LiminfForme.lean`](../../SciencesCalcul/Mathematiques/Riemann200/riemann200_lean/Riemann200/LiminfForme.lean) — même maison que [`serre100_lean/`](../../SciencesCalcul/Mathematiques/Serre100/serre100_lean/). Le carnet capstone citant la sous-série depuis la racine reste à poser.

### Partie 8 : Algèbre linéaire d'Axler (sous-série LINEAR, hébergée hors de cette série)

> Depuis le délestage [#29533](https://github.com/jsboige/CoursIA/issues/29533), la
> sous-série LINEAR et son lac `linear_lean` vivent sous
> [`SciencesCalcul/Mathematiques/AlgebreLineaire/`](../../SciencesCalcul/Mathematiques/AlgebreLineaire/README.md) ; le capstone
> `Lean-11c-Escalier-Algebre-Lineaire-Lean.ipynb` reste dans cette série.

| # | Notebook | Contenu | Durée |
|---|----------|---------|-------|
| LINEAR-01 | [LINEAR-01-Espaces-Vectoriels-Lean](../../SciencesCalcul/Mathematiques/AlgebreLineaire/LINEAR-01-Espaces-Vectoriels-Lean.ipynb) | La marche 1 du lac [`linear_lean`](../../SciencesCalcul/Mathematiques/AlgebreLineaire/linear_lean/README.md) exécutée nativement (kernel `lean4-wsl-linear`) : espaces vectoriels, sommes, sommes directes (Axler 1.31-1.45), dimension finie, bases, critères de bonne taille et Grassmann (2.19-2.43) — théorèmes du texte prouvés et délégués (empreinte `#print axioms` exécutée), exercices 1B.1-1B.2 résolus et quatre sorry-cibles documentées (baseline CI du lac, mandat 2026-11-03) | 40 min |
| LINEAR-02 | [LINEAR-02-Applications-Lineaires-Lean](../../SciencesCalcul/Mathematiques/AlgebreLineaire/LINEAR-02-Applications-Lineaires-Lean.ipynb) | La marche 2 en carnets natifs : espace des applications linéaires (Axler 3.5-3.10), composition, noyau/image (3.11-3.19), théorème du rang (3.21) et ses deux corollaires de dimension (3.22/3.24), inversibilité et isomorphismes (3.63-3.70) — 0 sorry dans la marche, `#check`/`#print axioms` exécutés in-kernel | 35 min |

> Numérotation : le notebook Confiance-Preuves-Native est en 24b (palier 24 Calibration) ; l'annexe A de Tegmark arrive en 36.

**Numéros qui manquent à la racine.** Plusieurs numéros, entre 13 et 43, ne sont portés par aucun fichier de ce dossier. Aucun carnet n'est perdu pour autant : chacun de ces numéros a été porté par un carnet qui a ensuite changé de numéro ou de série, ou n'a jamais été attribué. La table dit ce qu'il est devenu. Elle ne décide pas de ce que deviendra le numéro : le recensement et les gestes de remontée sont suivis dans [#26707](https://github.com/jsboige/CoursIA/issues/26707).

| Numéro manquant | Ce qui est arrivé au carnet | Où il est aujourd'hui |
|---|---|---|
| n° 13 | descendu dans la sous-série InformationQuantique | [Lean-13-Kochen-Specker-Lean-Python](../../SciencesCalcul/Physique/InformationQuantique/Lean-13-Kochen-Specker-Lean-Python.ipynb) |
| n° 13b | descendu dans la sous-série InformationQuantique | [Lean-13b-CHSH-Tsirelson-Lean](../../SciencesCalcul/Physique/InformationQuantique/Lean-13b-CHSH-Tsirelson-Lean.ipynb) |
| n° 13c | descendu dans la sous-série InformationQuantique | [Lean-13c-CHSH-Landau-Saturation-Lean](../../SciencesCalcul/Physique/InformationQuantique/Lean-13c-CHSH-Landau-Saturation-Lean.ipynb) |
| n° 13d | descendu dans la sous-série InformationQuantique | [Lean-13d-CHSH-Indeterminisme-Lean](../../SciencesCalcul/Physique/InformationQuantique/Lean-13d-CHSH-Indeterminisme-Lean.ipynb) |
| n° 13e | descendu dans la sous-série InformationQuantique | [Lean-13e-Conway-Theoreme-Libre-Arbitre-Lean-Python](../../SciencesCalcul/Physique/InformationQuantique/Lean-13e-Conway-Theoreme-Libre-Arbitre-Lean-Python.ipynb) |
| n° 13f | descendu dans la sous-série InformationQuantique | [Lean-13f-Correlation-Bell-Vide-Lean-Python](../../SciencesCalcul/Physique/InformationQuantique/Lean-13f-Correlation-Bell-Vide-Lean-Python.ipynb) |
| n° 13g | descendu dans la sous-série InformationQuantique | [Lean-13g-CGLMP-Mesures-Optimales-Lean-Python](../../SciencesCalcul/Physique/InformationQuantique/Lean-13g-CGLMP-Mesures-Optimales-Lean-Python.ipynb) |
| n° 13h | descendu dans la sous-série InformationQuantique | [Lean-13h-Maps-PPT-Borne-Lean-Python](../../SciencesCalcul/Physique/InformationQuantique/Lean-13h-Maps-PPT-Borne-Lean-Python.ipynb) |
| n° 13i | descendu dans la sous-série InformationQuantique | [Lean-13i-JeuxNonLocaux-I3322-Lean-Python](../../SciencesCalcul/Physique/InformationQuantique/Lean-13i-JeuxNonLocaux-I3322-Lean-Python.ipynb) |
| n° 18 | parti dans la série Search, puis descendu dans la sous-série Analyse | [Search-03e-AStar-Optimality-Lean-Python](../../Search/Part1-Foundations/InformedSearch/Search-03e-AStar-Optimality-Lean-Python.ipynb) ; [ANALYSE-01-Sendov-Lean-Python](../../SciencesCalcul/Mathematiques/Analyse/ANALYSE-01-Sendov-Lean-Python.ipynb) |
| n° 19b | descendu dans la sous-série Analyse | [Lean-19b-Borne-Chernoff-Python](../../SciencesCalcul/Mathematiques/Analyse/Lean-19b-Borne-Chernoff-Python.ipynb) |
| n° 19c | descendu dans la sous-série Analyse | [Lean-19c-Borne-Bernstein-Python](../../SciencesCalcul/Mathematiques/Analyse/Lean-19c-Borne-Bernstein-Python.ipynb) |
| n° 20 | descendu dans la sous-série Analyse, avec ses deux jumeaux | [Lean-20-Capstone-Digestions-Tao-Python](../../SciencesCalcul/Mathematiques/Analyse/Lean-20-Capstone-Digestions-Tao-Python.ipynb), [jumeau C#](../../SciencesCalcul/Mathematiques/Analyse/Lean-20-Capstone-Digestions-Tao-CSharp.ipynb), [jumeau Rust](../../SciencesCalcul/Mathematiques/Analyse/Lean-20-Capstone-Digestions-Tao-Rust.ipynb) |
| n° 22 | descendu dans les sous-séries MIMO et Galois | [MIMO-02-Detection-Flips-Lean-Python](../../SciencesCalcul/Informatique/InformationTheory/MIMO-02-Detection-Flips-Lean-Python.ipynb) ; [GALOIS-03-Probleme-Inverse-M23-Python](../../SciencesCalcul/Mathematiques/Galois/GALOIS-03-Probleme-Inverse-M23-Python.ipynb) |
| n° 23 | descendu dans la sous-série Galois (devenu 22), puis dans la sous-série Verif | [VERIF-02-ERC20-Invariant-Lean-Python](../../SciencesCalcul/Informatique/Verification/VERIF-02-ERC20-Invariant-Lean-Python.ipynb), ligne 23 du fil de lecture |
| n° 24 | descendu dans la sous-série Verif | [VERIF-04-Calibration-Lean](../../SciencesCalcul/Informatique/Verification/VERIF-04-Calibration-Lean.ipynb), ligne 24 du fil de lecture |
| n° 25 | descendu dans les sous-séries MIMO et Verif | [MIMO-01-Descente-Budget-Lean-Python](../../SciencesCalcul/Informatique/InformationTheory/MIMO-01-Descente-Budget-Lean-Python.ipynb) ; [VERIF-05-Coherence-et-Temoin-Python](../../SciencesCalcul/Informatique/Verification/VERIF-05-Coherence-et-Temoin-Python.ipynb), ligne 25 du fil de lecture |
| n° 30 | remonté en 28, puis descendu dans la sous-série Grothendieck | [Lean-28-Complex-Structure-S6-Python](Lean-28-Complex-Structure-S6-Python.ipynb) ; `GROTH-06-FormalGroups-Lean`, ligne « GROTH-06 » du fil de lecture |
| n° 31 | descendu dans la série Langlands et dans la sous-série Analyse | [06-operateurs-de-hecke-natif](../../SciencesCalcul/Mathematiques/Langlands/06-operateurs-de-hecke-natif.ipynb) ; [ANALYSE-14-Euler-Navier-Stokes-Python](../../SciencesCalcul/Mathematiques/Analyse/ANALYSE-14-Euler-Navier-Stokes-Python.ipynb) |
| n° 32 | remonté en 30, puis descendu dans la sous-série Grothendieck | le même carnet que pour le 30 : `GROTH-06-FormalGroups-Lean` |
| n° 33 | descendu dans la sous-série Analyse | [Lean-33-Distribution-Spaces-Lean](../../SciencesCalcul/Mathematiques/Analyse/Lean-33-Distribution-Spaces-Lean.ipynb) |
| n° 34 | descendu dans la sous-série Verif | [VERIF-06-Calculabilite-et-Limites-Lean-Python](../../SciencesCalcul/Informatique/Verification/VERIF-06-Calculabilite-et-Limites-Lean-Python.ipynb), ligne 34 du fil de lecture |
| n° 35 | jamais attribué à un fichier | réservé un temps à Confiance-Preuves-Native, qui a été livré en 24b : [VERIF-01-Confiance-Preuves-Lean](../../SciencesCalcul/Informatique/Verification/VERIF-01-Confiance-Preuves-Lean.ipynb) |
| n° 38 | parti dans la série Geometry, en gardant son numéro | [Lean-38-Capstone-Geometry-Lean-Python](../../SciencesCalcul/Mathematiques/Geometry/Lean-38-Capstone-Geometry-Lean-Python.ipynb) et [son jumeau C#](../../SciencesCalcul/Mathematiques/Geometry/Lean-38-Capstone-Geometry-Lean-CSharp.ipynb) |
| n° 40 | remonté en 29 | [Lean-29-Capstone-Langlands-Python](Lean-29-Capstone-Langlands-Python.ipynb) |
| n° 41 | remonté en 21 | [Lean-21-Capstone-MIMO-Python](Lean-21-Capstone-MIMO-Python.ipynb) |
| n° 43 | parti dans la série Complexity | [Complexity-08h-Borne-Couverture-C24-14-4-Lean-Python](../../SciencesCalcul/Informatique/Complexity/Complexity-08h-Borne-Couverture-C24-14-4-Lean-Python.ipynb) |

**Durée totale** : le décompte par notebook vit dans le catalogue généré (`CATALOG-STATUS`) — il dérive à chaque ajout.

## Acquis d'apprentissage

A l'issue de la série, vous saurez :

- **Modéliser** un raisonnement mathématique dans le Calcul des Constructions : types dépendants, univers, propositions comme types (Curry-Howard). Notebooks 2-3 ancrent ces objets sur des exemples concrets (Vector, propositions logiques) plutôt que sur de l'abstraction nue.

- **Prouver** un théorème en mode tactique avec les briques Mathlib : `intro`/`apply`/`exact`/`rfl` pour la structure, `ring`/`linarith`/`omega`/`simp` pour l'arithmétique et la simplification, `induction`/`cases`/`rcases` pour l'analyse de cas. Notebooks 4-6.

- **Intégrer un LLM** au workflow de preuve : patterns LeanCopilot et AlphaProof (n-best, MCTS), prompts goal-aware, comparaison ND-search vs CoT, agents APOLLO/Erdos — fiables surtout sur les preuves courtes, limites persistantes sur les preuves longues et la couverture Mathlib (usage en assistant, pas en oracle). Notebooks 7-9.

- **Tracer et explorer** une base de preuves à grande échelle : LeanDojo (parsing AST, theorem extraction, interaction Dojo), réseaux de neurones vérifiés via IBP/CROWN (TorchLean). Notebooks 10-11.

- **Porter** un théorème de recherche en Lean 4 : théorème de sensibilité (Huang 2019, hypercube et signing matrix), théorème de Kochen-Specker (Cabello 18 vecteurs, argument de parité, contextuality quantique). Notebooks 12, 13.

- **Lire le langage grothendieckien** dans Mathlib 4 : catégories et foncteurs, cribles et topologies de Grothendieck, faisceaux, schémas et sites, morphismes étales/lisses — comme entrée vers la géométrie algébrique formalisée. Carnet GROTH-02.

- **Situer l'oeuvre de Conway** dans sa largeur : des nombres surréels au Monstrous Moonshine, du réseau de Leech au théorème du libre arbitre, en exécutant les premières noix formalisées (Doomsday, Look-and-Say, Nim, Angel, Life) directement depuis le projet conway_lean (0 sorry). Notebook 16.

- **Explorer les noix de Conway** en Lean 4 : Game of Life as Computation, Doomsday, FRACTRAN, Look-and-Say, Nim, Angel — port formel de résultats combinatoires iconiques. Notebooks Lean-16, GOL-01, GOL-02, GOL-03 et Lean-16b.

- **Comprendre le théorème du libre arbitre** (Conway-Kochen) : les axiomes SPIN/TWIN/MIN, l'argument en deux temps qui réduit le cas à deux particules au théorème de Kochen-Specker (Notebook 13), et la lecture honnête de sa portée (ce qu'il dit et ne dit pas) — adossé à `FreeWillTheorem.lean` (0 sorry). Notebook Lean-13e.

- **Lire un résultat de recherche frais** (OQP 12 : la corrélation de Bell du vide du champ scalaire massif atteint la borne classique au-delà d'une séparation finie) : la quantité β de Summers-Werner et son pont de normalisation avec le score CHSH des carnets 13b-13d, le corrélateur du vide et sa décroissance exponentielle, un jouet à deux qubits qui sépare intrication et violation, l'énoncé du théorème, sa structure de preuve et les limites honnêtes d'un préprint formalisé en Lean 4 par des agents IA. Notebook Lean-13f.
- **Lire un résultat de recherche frais** (OQP 38 : la conjecture « PPT au carré » est fausse — des maps PPT dont la composition n'est pas entanglement breaking existent — mais 2(d−1) maps PPT composent toujours en EB) : le vocabulaire auto-contenu (transposition partielle, matrice de Choi, PPT opérateur vs map, entanglement breaking), la famille jouet de Werner–Holevo où la fenêtre PPT et la loi de composition se vérifient numériquement, le carré des poids sous auto-composition, la lecture du `Challenge.lean` amont et l'inventaire honnête du lake (aucune déclaration PPT). Notebook Lean-13h.
- **Recalculer la valeur quantique d'une inégalité de Bell hors de la famille CHSH** (I3322 : 3 mesures binaires par parti, borne locale 4) sur CPU avec l'algorithme itératif de Pál–Vértesi (see-saw état/mesures), le valider sur un cas à réponse connue (CHSH, 2√2), tracer la courbe valeur × dimension locale et y lire ce que la dimension achète (ici : rien — courbe plate, saturée aux qubits) ; et poser une annonce non relue (site auto-édité + 4 préprints) **côte à côte** avec la mesure, sans la trancher. Notebook Lean-13i.

- **Nommer les maximisateurs d'une inégalité de Bell qudit** (OQP 27 : classification des mesures projectives qui atteignent la borne CGLMP sur un état maximalement intriqué — les mesures à phase de Fourier, à une unitaire commune et une structure ⊗I_k près) : reconstruire le joueur aux conventions de la formalisation amont, vérifier l'atteinte de la forme fermée et le cas d'égalité n = d·k, mesurer le seuil de visibilité du témoin sous bruit uniforme, et lire les contre-résultats d = 2^m qui séparent « optimal pour la valeur » et « optimal en tout ». Notebook Lean-13g.

- **Franchir un barreau de l'échelle vérifier→construire** : reconnaître une source périodique Life (période, transitoire, cadence d'émission mesurées sur le canon de Gosper), chercher à en générer une dans un budget borné (zéro calibré par contrôle positif), et certifier la périodicité du noyau par un prédicat `Grid` évalué sur horizon fini — l'écart structurel entre vérificateur et constructeur. Notebook GOL-04.

- **Formaliser les invariants de nœuds** : PD-codes, mouvements de Reidemeister et tricolorabilité de Fox, en s'appuyant sur le companion `knot_lean` (transfert de tricolorabilité le long d'un twist R1 connecté, preuve forward sorry-free + backward partielle). Notebooks 17a, 17b.

- **Lire le paysage galoisien moderne** : la preuve formelle que **M₂₃ (groupe sporadique de Mathieu d'ordre 10 200 960) est simple** est *vendored* dans le companion `Galois/galois_lean/` (août 2026, Apache-2.0) ; la réalisation galoisienne — *M₂₃ groupe de Galois sur ℚ* — est **prouvée** dans le préprint (Huang–Jackson–Lee–Poonen–Pries–Zhang, arXiv:2608.08538, 9 août 2026 : polynôme explicite f₁ de degré 23, identification `23T5`) mais **non formalisée** — le notebook [GALOIS-03](../../SciencesCalcul/Mathematiques/Galois/GALOIS-03-Probleme-Inverse-M23-Python.ipynb) exécute la preuve formelle côté groupe et vérifie f₁ computationnellement, les deux énoncés soigneusement distingués.

- **Construire le témoin d'une incohérence** : le Dutch book de de Finetti — si les prix violent l'inclusion-exclusion, un livret (+1,+1,−1,−1) encaisse l'écart uniformément dans tous les états (miroir exact du lake `decision_theory_lean`, arithmétique exacte `Fraction`), et un balayage borné certifie l'absence de livre sur le système réparé ; symétriquement, seule la transformation **affine** d'une utilité vNM préserve les préférences (0 divergence) quand le carré en fabrique (124 sur les 2145 paires de 66 loteries). Notebook 25.

- **Séparer exposition et vérification d'un résultat formel profond** : relire les chaînes Euler/BKM et les deux adaptateurs Navier–Stokes sans confondre leur portée mathématique avec l'acceptation mécanique, puis re-dériver un verdict fail-closed depuis huit termes indépendants — identité, dépendances, toolchain, confinement, axiomes, intégrité et deux gates exacts. Notebook 31.

Pour l'état formel détaillé des modules support (preuves résolues vs `sorry` résiduels), voir [LEAN_INVENTORY.md](../../GameTheory/LEAN_INVENTORY.md), le [README du projet conway_lean](../../SciencesCalcul/Informatique/Automata/conway_lean/README.md), et le [README du projet grothendieck_lean](../../SciencesCalcul/Mathematiques/Grothendieck/grothendieck_lean/README.md).

La table de réallocation de la série — pour chaque carnet : chemin actuel, destination hors `Lean/`, motif, lac et références de CI à réécrire, liens entrants et PRs ouvertes qui bloquent — est dans [`LEAN_REALLOCATION.md`](LEAN_REALLOCATION.md). C'est un inventaire : il ne déplace rien par lui-même, il dit ce que chaque fournée de déplacement aura à exécuter.

## Statut de maturité

| # | Notebook | Cellules (code) | Exercices | Statut |
|---|----------|-----------------|-----------|--------|
| 0 | [Lean-00-Entrer-Par-Le-Jeu-Python](Lean-00-Entrer-Par-Le-Jeu-Python.ipynb) | 10 | 3 | **NOUVEAU** (kernel python3) |
| 1 | [Lean-01-Setup-Lean-Python](Lean-01-Setup-Lean-Python.ipynb) | 8 | 0 | **COMPLET** |
| 2 | [Lean-02-Dependent-Types-Lean](Lean-02-Dependent-Types-Lean.ipynb) | 29 | 2 | **COMPLET** |
| 3 | [Lean-03-Propositions-Proofs-Lean](Lean-03-Propositions-Proofs-Lean.ipynb) | 26 | 2 | **COMPLET** |
| 3b | [Lean-03b-Formalized-Formal-Logic-Lean-Python](Lean-03b-Formalized-Formal-Logic-Lean-Python.ipynb) | 9 | 3 | **NOUVEAU** (kernel python3 + lake `formal_logic_lean`) |
| 4 | [Lean-04-Quantifiers-Lean](Lean-04-Quantifiers-Lean.ipynb) | 25 | 3 | **COMPLET** |
| 5 | [Lean-05-Tactics-Lean](Lean-05-Tactics-Lean.ipynb) | 34 | 3 | **COMPLET** |
| 6 | [Lean-06-Mathlib-Essentials-Lean](Lean-06-Mathlib-Essentials-Lean.ipynb) | 23 | 8 | **COMPLET** |
| 7 | [Lean-07-LLM-Intégration](Lean-07-LLM-Integration-Lean-Python.ipynb) | 21 | 3 | **COMPLET** |
| 7b | [Lean-07b-Examples-Python](Lean-07b-Examples-Python.ipynb) | 14 | 3 | **COMPLET** |
| 8 | [Lean-08-Agentic-Proving-Python](Lean-08-Agentic-Proving-Python.ipynb) | 12 | 3 | **COMPLET** |
| 8b | [Lean-08b-Erdos-Formal-Conjectures-Lean](Lean-08b-Erdos-Formal-Conjectures-Lean.ipynb) | 11 | 0 | **NOUVEAU** (kernel `lean4-wsl-groth16200`) |
| 8c | [Lean-08c-TauCeti-Feuille-Route-Noyau-Grille](Lean-08c-TauCeti-Feuille-Route-Noyau-Grille-Lean-Python.ipynb) | 21 | 3 | **NOUVEAU** (kernel `python3-lean`) |
| 9 | [Lean-09-SK-Multi-Agents-Lean-Python](Lean-09-SK-Multi-Agents-Lean-Python.ipynb) | 24 | 3 | **COMPLET** |
| 10 | [Lean-10-LeanDojo-Lean-Python](Lean-10-LeanDojo-Lean-Python.ipynb) | 26 | 3 | **COMPLET** |
| 10b | [Lean-10b-LeanDojo-v2-Pantograph-Lean-Python](Lean-10b-LeanDojo-v2-Pantograph-Lean-Python.ipynb) | 14 | 0 | **NOUVEAU** (Python `leandojo-v2` ; C# `.net-csharp`) |
| 11 | [Lean-11-TorchLean-Lean](Lean-11-TorchLean-Lean.ipynb) | 13 | 3 | **COMPLET** |
| 11b | [Lean-11b-TorchLean-Python](Lean-11b-TorchLean-Python.ipynb) | 19 | 3 | **COMPLET** |
| 11c | [Lean-11c-Escalier-Algebre-Lineaire-Lean](Lean-11c-Escalier-Algebre-Lineaire-Lean.ipynb) | 8 | 3 | **NOUVEAU** (kernel `lean4-wsl-linear`, lac `linear_lean`) |
| 12 | [Lean-12-Sensitivity-Theorem-Lean-Python](Lean-12-Sensitivity-Theorem-Lean-Python.ipynb) | 14 | 3 | **NOUVEAU** |
| 12b | [Lean-12b-Sensitivity-Theorem-Lean](Lean-12b-Sensitivity-Theorem-Lean.ipynb) | 8 | 3 | **NOUVEAU** (kernel `lean4-wsl`) |
| 12c | [Lean-12c-Tensor-Product-Representations-Lean](Lean-12c-Tensor-Product-Representations-Lean.ipynb) | 10 | 3 | **NOUVEAU** (kernel `lean4-wsl`) |
| 13 | [Lean-13-Kochen-Specker-Lean-Python](../../SciencesCalcul/Physique/InformationQuantique/Lean-13-Kochen-Specker-Lean-Python.ipynb) | 20 | 3 | **NOUVEAU** |
| 13b | [Lean-13b-CHSH-Tsirelson-Lean](../../SciencesCalcul/Physique/InformationQuantique/Lean-13b-CHSH-Tsirelson-Lean.ipynb) | 8 | 3 | **NOUVEAU** (kernel `lean4-wsl-conway`) |
| 13c | [Lean-13c-CHSH-Landau-Saturation-Lean](../../SciencesCalcul/Physique/InformationQuantique/Lean-13c-CHSH-Landau-Saturation-Lean.ipynb) | 11 | 3 | **NOUVEAU** (kernel `lean4-wsl-conway`) |
| 13d | [Lean-13d-CHSH-Indeterminisme-Lean](../../SciencesCalcul/Physique/InformationQuantique/Lean-13d-CHSH-Indeterminisme-Lean.ipynb) | 10 | 3 | **NOUVEAU** (kernel `lean4-wsl-conway`) |
| 13e | [Lean-13e-Conway-Theoreme-Libre-Arbitre-Lean-Python](../../SciencesCalcul/Physique/InformationQuantique/Lean-13e-Conway-Theoreme-Libre-Arbitre-Lean-Python.ipynb) | 21 | 4 | **NOUVEAU** (hommage) |
| 13f | [Lean-13f-Correlation-Bell-Vide-Lean-Python](../../SciencesCalcul/Physique/InformationQuantique/Lean-13f-Correlation-Bell-Vide-Lean-Python.ipynb) | 14 | 3 | **NOUVEAU** (digest OQP 12) |
| 13g | [Lean-13g-CGLMP-Mesures-Optimales-Lean-Python](../../SciencesCalcul/Physique/InformationQuantique/Lean-13g-CGLMP-Mesures-Optimales-Lean-Python.ipynb) | 10 | 3 | **NOUVEAU** (digest OQP 27) |
| 13h | [Lean-13h-Maps-PPT-Borne-Lean-Python](../../SciencesCalcul/Physique/InformationQuantique/Lean-13h-Maps-PPT-Borne-Lean-Python.ipynb) | 15 | 3 | **NOUVEAU** (digest OQP 38) |
| 13i | [Lean-13i-JeuxNonLocaux-I3322-Lean-Python](../../SciencesCalcul/Physique/InformationQuantique/Lean-13i-JeuxNonLocaux-I3322-Lean-Python.ipynb) | 12 | 3 | **NOUVEAU** (kernel `python3-lean`) |
| 14 | [Lean-14-Finiteness-Derivatives-Lean-Python](Lean-14-Finiteness-Derivatives-Lean-Python.ipynb) | 6 | 3 | **NOUVEAU** |
| 14b | [Lean-14b-Finiteness-Lean](Lean-14b-Finiteness-Lean.ipynb) | 10 | 3 | **NOUVEAU** (kernel `lean4-wsl`) |
| GROTH-02 | [Grothendieck/GROTH-02-Tribut-Python](../../SciencesCalcul/Mathematiques/Grothendieck/GROTH-02-Tribut-Python.ipynb) | 15 | 4 | **NOUVEAU** (hommage) |
| GROTH-03 | [Grothendieck/GROTH-03-Atelier-Python](../../SciencesCalcul/Mathematiques/Grothendieck/GROTH-03-Atelier-Python.ipynb) | 18 | 3 | **NOUVEAU** |
| GROTH-04 | [Grothendieck/GROTH-04-Companion-Lean](../../SciencesCalcul/Mathematiques/Grothendieck/GROTH-04-Companion-Lean.ipynb) | 20 | 0 | **NOUVEAU** (kernel `lean4-wsl`) |
| 15 | [Lean-15-Lean-Grothendieck-Visuel-Python](Lean-15-Lean-Grothendieck-Visuel-Python.ipynb) | 17 | 3 | **NOUVEAU** (kernel `python3`) |
| 15b | [Lean-15b-Monodromie-Groupe-Fondamental-Lean-Python](Lean-15b-Monodromie-Groupe-Fondamental-Lean-Python.ipynb) | 15 | 3 | **NOUVEAU** (kernel `python3`) |
| 16 | [Lean-16-Conway-Homme-et-Oeuvre-Lean-Python](Lean-16-Conway-Homme-et-Oeuvre-Lean-Python.ipynb) | 16 | 3 | **NOUVEAU** (hommage) |
| GOL-01 | [JeuDeLaVie/GOL-01-Regles-Vie-Lean-Python](../../SciencesCalcul/Informatique/Automata/GOL-01-Regles-Vie-Lean-Python.ipynb) | 20 | 4 | **NOUVEAU** (hommage) |
| GOL-02 | [JeuDeLaVie/GOL-02-Golly-Python](../../SciencesCalcul/Informatique/Automata/GOL-02-Golly-Python.ipynb) | 18 | 4 | **NOUVEAU** (hommage) |
| GOL-03 | [JeuDeLaVie/GOL-03-Vie-Lean](../../SciencesCalcul/Informatique/Automata/GOL-03-Vie-Lean.ipynb) | 12 | 3 | **NOUVEAU** (hommage, kernel `lean4-wsl`) |
| 16b | [Lean-16b-Conway-FRACTRAN-Lean](Lean-16b-Conway-FRACTRAN-Lean.ipynb) | 8 | 3 | **NOUVEAU** (kernel `lean4-wsl`) |
| GOL-04 | [JeuDeLaVie/GOL-04-Canons-Python](../../SciencesCalcul/Informatique/Automata/GOL-04-Canons-Python.ipynb) | 9 | 3 | **NOUVEAU** |
| GOL-05 | [JeuDeLaVie/GOL-05-Pattern-Tour-Lean](../../SciencesCalcul/Informatique/Automata/GOL-05-Pattern-Tour-Lean.ipynb) | 9 | 3 | **NOUVEAU** (kernel `lean4-wsl`) |
| GOL-06 | [JeuDeLaVie/GOL-06-Translateur-Life-Python](../../SciencesCalcul/Informatique/Automata/GOL-06-Translateur-Life-Python.ipynb) | 8 | 3 | **NOUVEAU** |
| GOL-07 | [JeuDeLaVie/GOL-07-Hashlife-Correctness-Lean](../../SciencesCalcul/Informatique/Automata/GOL-07-Hashlife-Correctness-Lean.ipynb) | 20 | 3 | **NOUVEAU** (kernel `lean4-wsl`) |
| GOL-08 | [JeuDeLaVie/GOL-08-Loi-II-Translateur-Life-Python](../../SciencesCalcul/Informatique/Automata/GOL-08-Loi-II-Translateur-Life-Python.ipynb) | 10 | 3 | **NOUVEAU** (kernel `python3`) |
| GOL-09 | [JeuDeLaVie/GOL-09-Perplexite-Structurelle-Hashlife-Python](../../SciencesCalcul/Informatique/Automata/GOL-09-Perplexite-Structurelle-Hashlife-Python.ipynb) | 6 | 0 | **NOUVEAU** (kernel `python3`) |
| 17 | [Lean-17-Conway-Bridge-to-Knots-Python](Lean-17-Conway-Bridge-to-Knots-Python.ipynb) | 6 | 0 | **NOUVEAU** (kernel `python3`) |
| KNOTS-01 | [../../SciencesCalcul/Mathematiques/Noeuds/KNOTS-01-Conway-Proofs-Lean-Python](../../SciencesCalcul/Mathematiques/Noeuds/KNOTS-01-Conway-Proofs-Lean-Python.ipynb) | 14 | 5 | **NOUVEAU** (kernel `python3-lean`) |
| KNOTS-02 | [../../SciencesCalcul/Mathematiques/Noeuds/KNOTS-02-Invariants-Python](../../SciencesCalcul/Mathematiques/Noeuds/KNOTS-02-Invariants-Python.ipynb) | 27 | 5 | **NOUVEAU** (kernel `python3`) |
| KNOTS-03 | [../../SciencesCalcul/Mathematiques/Noeuds/KNOTS-03-Companion-Formel-Lean-Python](../../SciencesCalcul/Mathematiques/Noeuds/KNOTS-03-Companion-Formel-Lean-Python.ipynb) | 17 | 3 | **NOUVEAU** (kernel `python3`) |
| 19 | [Lean-19-Detection-MIMO-Index-Python](Lean-19-Detection-MIMO-Index-Python.ipynb) | 7 | 3 | **NOUVEAU** |
| 19b | [Lean-19b-Borne-Chernoff-Python](../../SciencesCalcul/Mathematiques/Analyse/Lean-19b-Borne-Chernoff-Python.ipynb) | 7 | 3 | **NOUVEAU** (kernel `python3`) |
| 19c | [Lean-19c-Borne-Bernstein-Python](../../SciencesCalcul/Mathematiques/Analyse/Lean-19c-Borne-Bernstein-Python.ipynb) | 6 | 0 | **NOUVEAU** (kernel `python3`) |
| 19d | [Lean-19d-Inference-Bayesian-Beta-Binomial-Python](Lean-19d-Inference-Bayesian-Beta-Binomial-Python.ipynb) | 8 | 0 | **NOUVEAU** (kernel `python3`) |
| 18 | [Search-03e-AStar-Optimality-Lean-Python](../../Search/Part1-Foundations/InformedSearch/Search-03e-AStar-Optimality-Lean-Python.ipynb) | 11 | 0 | **NOUVEAU** |
| 20 | [Lean-20-Capstone-Digestions-Tao-Python](../../SciencesCalcul/Mathematiques/Analyse/Lean-20-Capstone-Digestions-Tao-Python.ipynb) | 5 | 3 | **NOUVEAU** |
| ANALYSE-01 | [ANALYSE-01-Sendov-Lean-Python](../../SciencesCalcul/Mathematiques/Analyse/ANALYSE-01-Sendov-Lean-Python.ipynb) | 10 | 0 | **NOUVEAU** (kernel `python3`) |
| ANALYSE-02 | [ANALYSE-02-Tao-Lean-Python](../../SciencesCalcul/Mathematiques/Analyse/ANALYSE-02-Tao-Lean-Python.ipynb) | 9 | 0 | **NOUVEAU** (kernel `python3`) |
| ANALYSE-03 | [ANALYSE-03-PFR-Lean](../../SciencesCalcul/Mathematiques/Analyse/ANALYSE-03-PFR-Lean.ipynb) | 9 | 3 | **NOUVEAU** (kernel `lean4-wsl`) |
| ANALYSE-04 | [ANALYSE-04-PFR-Primitives-Python](../../SciencesCalcul/Mathematiques/Analyse/ANALYSE-04-PFR-Primitives-Python.ipynb) | 11 | 4 | **NOUVEAU** (kernel `python3`) |
| ANALYSE-05 | [ANALYSE-05-KLS-Lean-Python](../../SciencesCalcul/Mathematiques/Analyse/ANALYSE-05-KLS-Lean-Python.ipynb) | 12 | 3 | **NOUVEAU** (kernel `python3`) |
| ANALYSE-09 | [ANALYSE-09-Tuilage-Aperiodique-Python](../../SciencesCalcul/Mathematiques/Analyse/ANALYSE-09-Tuilage-Aperiodique-Python.ipynb) | 5 | 3 | **NOUVEAU** (kernel `python3`) |
| MIMO-01 | [MIMO-01-Descente-Budget-Lean-Python](../../SciencesCalcul/Informatique/InformationTheory/MIMO-01-Descente-Budget-Lean-Python.ipynb) | 9 | 4 | **NOUVEAU** |
| MIMO-02 | [MIMO-02-Detection-Flips-Lean-Python](../../SciencesCalcul/Informatique/InformationTheory/MIMO-02-Detection-Flips-Lean-Python.ipynb) | 14 | 4 | **NOUVEAU** |
| MIMO-03 | [MIMO-03-Converse-Native-Lean](../../SciencesCalcul/Informatique/InformationTheory/MIMO-03-Converse-Native-Lean.ipynb) | 16 | 0 | **NOUVEAU** (kernel `lean4-wsl`) |
| MIMO-04 | [MIMO-04-Capstone-Digestion-Python](../../SciencesCalcul/Informatique/InformationTheory/MIMO-04-Capstone-Digestion-Python.ipynb) | 9 | 3 | **NOUVEAU** (kernel python3, capstone de la sous-série) |
| GALOIS-03 | [GALOIS-03-Probleme-Inverse-M23-Python](../../SciencesCalcul/Mathematiques/Galois/GALOIS-03-Probleme-Inverse-M23-Python.ipynb) | 20 | 0 | **NOUVEAU** (kernel `python3`) |
| 23 | [VERIF-02-ERC20-Invariant-Lean-Python](../../SciencesCalcul/Informatique/Verification/VERIF-02-ERC20-Invariant-Lean-Python.ipynb) | 7 | 3 | **NOUVEAU** (lecture statique Python du lake) |
| 23b | [VERIF-03-ERC20-Invariant-Lean](../../SciencesCalcul/Informatique/Verification/VERIF-03-ERC20-Invariant-Lean.ipynb) | 9 | 2 | **NOUVEAU** (kernel `lean4-wsl`) |
| 24 | [VERIF-04-Calibration-Lean](../../SciencesCalcul/Informatique/Verification/VERIF-04-Calibration-Lean.ipynb) | 14 | 0 | **NOUVEAU** (kernel `lean4-wsl`) |
| 24b | [VERIF-01-Confiance-Preuves-Lean](../../SciencesCalcul/Informatique/Verification/VERIF-01-Confiance-Preuves-Lean.ipynb) | 10 | 3 | **NOUVEAU** (kernel `lean4-wsl`, lake `mathlib_examples`, piste Dougherty/von Hippel) |
| 25 | [VERIF-05-Coherence-et-Temoin-Python](../../SciencesCalcul/Informatique/Verification/VERIF-05-Coherence-et-Temoin-Python.ipynb) | 8 | 5 | **NOUVEAU** (kernel python3, miroir exact du lake) |
| 26 | [Lean-26-Munkres-Tribute-Lean](Lean-26-Munkres-Tribute-Lean.ipynb) | 9 | 3 | **NOUVEAU** (hommage, kernel `lean4-wsl`) |
| 27 | [Lean-27-EdgeColoring-Tutte-Lean](Lean-27-EdgeColoring-Tutte-Lean.ipynb) | 7 | 3 | **NOUVEAU** (kernel `lean4-wsl`, compagnon App-22) |
| 28 | [Lean-28-Complex-Structure-S6-Python](Lean-28-Complex-Structure-S6-Python.ipynb) | 12 | 3 | **NOUVEAU** (kernel python3, reproduction du dépôt piné) |
| LANG-06 | [06-operateurs-de-hecke-natif](../../SciencesCalcul/Mathematiques/Langlands/06-operateurs-de-hecke-natif.ipynb) | 19 | 6 | **NOUVEAU** (kernel `lean4-wsl`) |
| GROTH-06 | [Grothendieck/GROTH-06-FormalGroups-Lean](../../SciencesCalcul/Mathematiques/Grothendieck/GROTH-06-FormalGroups-Lean.ipynb) | 11 | 3 | **NOUVEAU** (kernel `lean4-wsl`) |
| 31 | [ANALYSE-14-Euler-Navier-Stokes-Python](../../SciencesCalcul/Mathematiques/Analyse/ANALYSE-14-Euler-Navier-Stokes-Python.ipynb) | 4 | 3 | **NOUVEAU** (kernel `python3`, reproduction pinée et double noyau) |
| 33 | [Lean-33-Distribution-Spaces-Lean](../../SciencesCalcul/Mathematiques/Analyse/Lean-33-Distribution-Spaces-Lean.ipynb) | 8 | 3 | **NOUVEAU** (kernel `lean4-wsl`) |
| 34 | [VERIF-06-Calculabilite-et-Limites-Lean-Python](../../SciencesCalcul/Informatique/Verification/VERIF-06-Calculabilite-et-Limites-Lean-Python.ipynb) | 12 | 0 | **NOUVEAU** (kernel `python3` + lake `formal_logic_lean`) |
| 34b | [VERIF-07-FairBot-Loeb-Lean-Python](../../SciencesCalcul/Informatique/Verification/VERIF-07-FairBot-Loeb-Lean-Python.ipynb) | 14 | 3 | **NOUVEAU** (kernel `python3`) |
| 36 | [Lean-36-Structures-Finies-MUH-Lean](Lean-36-Structures-Finies-MUH-Lean.ipynb) | 11 | 3 | **NOUVEAU** (kernel `lean4-wsl`, lake `tegmark_muh_lean`, Annexe A de Tegmark) |
| 37 | [Lean-37-Capstone-Serre100-Python](Lean-37-Capstone-Serre100-Python.ipynb) | 4 | 3 | **NOUVEAU** (kernel `python3-lean`) |
| 38 | [Lean-38-Capstone-Geometry-Lean-Python](../../SciencesCalcul/Mathematiques/Geometry/Lean-38-Capstone-Geometry-Lean-Python.ipynb) | 8 | 3 | **NOUVEAU** (kernel `python3`) |
| 39 | [Lean-39-Capstone-GOL-Python](Lean-39-Capstone-GOL-Python.ipynb) | 4 | 3 | **NOUVEAU** (kernel `python3-lean`) |
| 29 | [Lean-29-Capstone-Langlands-Python](Lean-29-Capstone-Langlands-Python.ipynb) | 9 | 3 | **NOUVEAU** (kernels `python3`, `rust`) |
| 21 | [Lean-21-Capstone-MIMO-Python](Lean-21-Capstone-MIMO-Python.ipynb) | 3 | 0 | **NOUVEAU** (kernel `python3`) |
| 42 | [Lean-42-Poincare-Conjecture-Python](Lean-42-Poincare-Conjecture-Python.ipynb) | 10 | 3 | **NOUVEAU** (kernel `python3`) |
| 44 | [Lean-44-Trace-Frobenius-1728-Lean](Lean-44-Trace-Frobenius-1728-Lean.ipynb) | 11 | 2 | **NOUVEAU** (kernel `lean4-wsl`, premier consommateur du lake `mathlib_examples`) |
| 45 | [Lean-45-Specification-Executable-Interpreteur-Certifie-Lean-Python](Lean-45-Specification-Executable-Interpreteur-Certifie-Lean-Python.ipynb) | 12 | 3 | **NOUVEAU** (kernel `python3-lean`) |
| 46 | [VERIF-10-Conjecture-De-Vaught-Python](../../SciencesCalcul/Informatique/Verification/VERIF-10-Conjecture-De-Vaught-Python.ipynb) | 7 | 3 | **NOUVEAU** (kernel `python3`, carnet descendu sous `Verification/`) |
| 47 | [Lean-47-Ultrafiltres-Tao-Sheydvasser-Python](Lean-47-Ultrafiltres-Tao-Sheydvasser-Python.ipynb) | 9 | 3 | **NOUVEAU** (kernel `python3`) |
| 48 | [Lean-48-MORPH-Compilateur-De-Proofs-Lean-Python](Lean-48-MORPH-Compilateur-De-Proofs-Lean-Python.ipynb) | 13 | 3 | **NOUVEAU** (kernel `python3`) |
| 49 | [VERIF-09-Compacite-Premier-Ordre-Python](../../SciencesCalcul/Informatique/Verification/VERIF-09-Compacite-Premier-Ordre-Python.ipynb) | 10 | 3 | **NOUVEAU** (kernel `python3`, lake `compactness_lean`, carnet et lac descendus sous `Verification/`) |
| LINEAR-01 | [LINEAR-01-Espaces-Vectoriels-Lean](../../SciencesCalcul/Mathematiques/AlgebreLineaire/LINEAR-01-Espaces-Vectoriels-Lean.ipynb) | 10 | 0 | **NOUVEAU** (kernel `lean4-wsl-linear`, lake `linear_lean`) |
| LINEAR-02 | [LINEAR-02-Applications-Lineaires-Lean](../../SciencesCalcul/Mathematiques/AlgebreLineaire/LINEAR-02-Applications-Lineaires-Lean.ipynb) | 9 | 0 | **NOUVEAU** (kernel `lean4-wsl-linear`, lake `linear_lean`) |

Lecture des cinq temps — la table ci-dessus dit si un carnet est complet ; la
[ligne des cinq temps](#la-ligne-des-cinq-temps--les-18-carnets--outil-) dit
jusqu'où il va sur la preuve : Spécification → recherche → Témoin →
vérification → Certificat. Pour les 18 carnets « outil », chaque ligne y
porte l'ambition, le dernier temps attesté sur une section ou un artefact,
et la limite explicite. Les deux lectures se complètent : un carnet
**COMPLET** peut s'arrêter au Témoin, et un carnet **NOUVEAU** peut porter
un certificat compilé.

Conventions de la série — l'état réel de chaque carnet se lit dans la table
ci-dessus (colonnes mesurées par `scripts/lean/lean_series_maturity.py`,
régénérées par `--write`) :
- Navigation header/footer avec liens vers notebooks précédent/suivant
- Plan de ce Notebook avec liens ancres (notebooks 2-4)
- Tableaux récapitulatifs en fin de section
- Exercices en nombre variable (colonne « Exercices ») ; les solutions, quand
  elles existent, sont rédigées dans le carnet même — pas systématiquement
  complètes

## Quick Start

```bash
# 1. Installer elan (gestionnaire Lean)
curl https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh -sSf | sh
elan default leanprover/lean4:stable

# 2. vérifier l'installation
lean --version    # Lean 4.x.x
elan show         # toolchain active

# 3. Ouvrir le premier notebook (WSL requis)
wsl -d Ubuntu -- bash -c "jupyter notebook Lean-01-Setup-Lean-Python.ipynb"
```

Pour les notebooks 7-10 (LLM), configurer `.env` avec `OPENAI_API_KEY`. Pour le prover daemon, voir section "Prover daemon".

---

## Prerequisites

- Connaissances de basé en logique mathématique
- Familiarité avec la programmation fonctionnelle (utile mais non obligatoire)
- Pour notebooks 7-8 : compte OpenAI/Anthropic pour APIs LLM (optionnel)

## Installation

### 1. Installer elan (gestionnaire de versions Lean)

```bash
# Linux/macOS
curl https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh -sSf | sh

# Windows (PowerShell)
Invoke-WebRequest -Uri https://raw.githubusercontent.com/leanprover/elan/master/elan-init.ps1 | Invoke-Expression
```

### 2. Installer Lean 4

```bash
elan default leanprover/lean4:stable
```

### 3. Installer le kernel Jupyter (optionnel)

```bash
# Créer un environnement conda
conda create -n lean4-jupyter python=3.10
conda activate lean4-jupyter

# Installer lean4_jupyter
pip install lean4_jupyter

# vérifier l'installation
jupyter kernelspec list
```

### 4. Dépendances Python et configuration des notebooks LLM

La commande `pip` installe les paquets des carnets Python. Lean-11b demande en plus PyTorch : `pip install "torch>=2.0"`. La configuration du fichier `.env` n'est utile que pour les carnets qui appellent un LLM.

```bash
cd MyIA.AI.Notebooks/SymbolicAI/Lean
pip install -r requirements.txt
cp .env.example .env
# Éditer .env et ajouter OPENAI_API_KEY ou ANTHROPIC_API_KEY
```

## Ressources externes

### Documentation Lean
- [Theorem Proving in Lean 4](https://leanprover.github.io/theorem_proving_in_lean4/)
- [Lean 4 Documentation](https://leanprover.github.io/lean4/doc/)
- [Mathematics in Lean](https://leanprover-community.github.io/mathematics_in_lean/)
- [lean4_jupyter GitHub](https://github.com/utensil/lean4_jupyter)

### Mathlib
- [Mathlib4 Documentation](https://leanprover-community.github.io/mathlib4_docs/)
- [Mathlib4 GitHub](https://github.com/leanprover-community/mathlib4)
- [Loogle - Recherche syntaxique](https://loogle.lean-lang.org/)
- [Moogle - Recherche sémantique](https://www.moogle.ai/)

### LLM et Preuves Automatiques
- [LeanCopilot](https://github.com/lean-dojo/LeanCopilot)
- [LeanDojo](https://leandojo.readthedocs.io/) - ML/LLM theorem proving
- [AlphaProof Paper Analysis](https://www.julian.ac/blog/2025/11/13/alphaproof-paper/)
- [APOLLO System](https://arxiv.org/html/2505.05758v1)
- [Erdos Problems Formalization](https://xenaproject.wordpress.com/2025/12/05/formalization-of-erdos-problems/)

### LeanDojo

- [LeanDojo Documentation](https://leandojo.readthedocs.io/)
- [LeanDojo Paper](https://arxiv.org/abs/2306.15626) (NeurIPS 2023)
- [lean4-example Repository](https://github.com/yangky11/lean4-example)

### TorchLean

- [TorchLean GitHub](https://github.com/lean-dojo/TorchLean) (public, MIT, toolchain Lean `v4.35.0`)
- [Papers: IBP, CROWN, LiRPA](https://github.com/lean-dojo/TorchLean#references)
- Lake de la série : `torchlean_lean/` (dépendance git épinglée, sibling des carnets 11/11b)

### Références académiques

| Référence | Couverture |
|-----------|------------|
| de Moura & Ullrich, "The Lean 4 Theorem Prover and Programming Language" (2021) | système Lean 4 |
| The mathlib Community, "The Lean Mathematical Library" (CPP 2020), arXiv:1910.09336 | Mathlib4 |
| Avigad, "Mathematics and Programming" (2024) — *Mathematics in Lean* | Fondations notebooks 1-5 |
| Jiang et al., "LeanDojo: Theorem Proving with Retrieval-Augmented Language Models" (NeurIPS 2023) | LeanDojo, notebooks 10 |
| First et al., "AlphaProof: Formal Math Reasoning" (DeepMind, 2024) | Notebook 7 |
| Song et al., "Towards Counting Forall: Neural Network Vérification via IBP, CROWN, and LiRPA" | TorchLean, notebooks 11 |
| Geanakoplos, "Three Brief Proofs of Arrow's Impossibility Theorem" (2005) | Cross-séries GameTheory |
| Sen, "Collective Choice and Social Welfare" (1970) | Cross-séries GameTheory |

## Document source

- Notebooks 1-5 basés sur : `D:\Dropbox\IA101\TPs\TP - Z3 - Tweety - Lean.pdf` (Section VI)
- Notebooks 6-8 basés sur : Recherches état de l'art 2025-2026

## Validation

```bash
# vérifier la structure des notebooks
python scripts/verify_notebooks.py MyIA.AI.Notebooks/SymbolicAI/Lean --quick

# vérifier l'installation Lean
lean --version
elan show
```

## Percées récentes (2024-2026)

| système | Accomplissement |
|---------|-----------------|
| **AlphaProof** (DeepMind) | Médaille d'argent IMO 2024 |
| **Harmonic Aristotle** | Résolution Erdos #124 variant (~30 ans ouvert) en 6h |
| **DeepSeek-Prover** | Résolution de problèmes Erdos 379, 987, 730, 198 |
| **Mathlib4** v4.31.0-rc1 | 4M+ lignes, utilisé par Terry Tao |

## Notes techniques

- **Lean 4** (pas Lean 3) - syntaxe moderne
- Preuves constructives + logique classique (via `open Classical`)
- Progression : termes -> tactiques -> Mathlib -> LLMs -> agents
- Kernel Jupyter : lean4_jupyter (recommandé)

## Structure des fichiers

```
Lean/
├── Lean-00-Entrer-Par-Le-Jeu-Python.ipynb       # Python kernel - entree dans Lean par le Natural Number Game 4 (nng4)
├── Lean-01-Setup-Lean-Python.ipynb              # Python kernel - diagnostics
├── Lean-02-Dependent-Types-Lean.ipynb    # Lean4 kernel
├── Lean-03-Propositions-Proofs-Lean.ipynb
├── Lean-03b-Formalized-Formal-Logic-Lean-Python.ipynb  # Python kernel - pont Tweety↔Lean (raisonneur + noyau, lake formal_logic_lean)
├── Lean-04-Quantifiers-Lean.ipynb
├── Lean-05-Tactics-Lean.ipynb
├── Lean-06-Mathlib-Essentials-Lean.ipynb
├── Lean-07-LLM-Integration-Lean-Python.ipynb    # Python kernel - APIs LLM
├── Lean-07b-Examples-Python.ipynb          # Python kernel - benchmarks
├── Lean-08-Agentic-Proving-Python.ipynb    # Python kernel - orchestration
├── Lean-08b-Erdos-Formal-Conjectures-Lean.ipynb # Lean4 (WSL, grothendieck-16200) kernel - pattern conjecture-as-sorry : EGZ Mathlib + Erdős-Moser restatée
├── Lean-08c-TauCeti-Feuille-Route-Noyau-Grille-Lean-Python.ipynb # Python kernel (python3-lean) - Tau Ceti : feuille de route lue, paquet épinglé, boucle noyau/grille, témoin négatif
├── Lean-09-SK-Multi-Agents-Lean-Python.ipynb    # Python kernel - Semantic Kernel
├── Lean-10-LeanDojo-Lean-Python.ipynb          # Python kernel - LeanDojo
├── Lean-10-LeanDojo-Lean-CSharp.ipynb          # .NET C# - pont Python.NET 3.1.0 vers l'organe lean_runner.py : LeanDojo 2.2.0 et Lean 4 exécutés réellement
├── Lean-10b-LeanDojo-v2-Pantograph-Lean-Python.ipynb # Python kernel (WSL venv leandojo-v2) - LeanDojo-v2 : DynamicDatabase + serveur RPC Pantograph
├── Lean-10b-LeanDojo-v2-Pantograph-Lean-CSharp.ipynb # .NET C# - port pédagogique ; traces LeanDojo/Pantograph citées, agrégats recalculés localement
├── Lean-11-TorchLean-Lean.ipynb         # Lean4 kernel - NN verification
├── Lean-11b-TorchLean-Python.ipynb  # Python kernel - Implémentation algorithmes
├── Lean-11c-Escalier-Algebre-Lineaire-Lean.ipynb  # Lean4 (WSL) kernel - capstone escalier vers la sous-série LINEAR (Axler ch. 1-3, lac linear_lean)
├── Lean-12-Sensitivity-Theorem-Lean-Python.ipynb # Python kernel - théorème de sensibilité (Huang 2019, hypercube, signing matrix)
├── Lean-12b-Sensitivity-Theorem-Lean.ipynb # Lean4 (WSL) kernel - companion natif du théorème de sensibilité (preuve 0-sorry du lake sensitivity_lean)
├── Lean-12c-Tensor-Product-Representations-Lean.ipynb # Lean4 (WSL) kernel - algèbre TPR : binding, unbinding, constituent surgery (jumeau empirique SL-13 SymbolicLearning)
├── Lean-15-Lean-Grothendieck-Visuel-Python.ipynb # Python kernel - visite guidée visuelle du corpus Grothendieck (7 figures, 3 exercices, sans lake)
├── Lean-15b-Monodromie-Groupe-Fondamental-Lean-Python.ipynb # Python kernel - monodromie et groupe fondamental (volet preuve, module Grothendieck.Monodromie du lac grothendieck_lean, 0 sorry)
├── Lean-16-Conway-Homme-et-Oeuvre-Lean-Python.ipynb # Python kernel - hommage Conway (l'homme et l'œuvre, noix exécutées depuis conway_lean)
├── Lean-16b-Conway-FRACTRAN-Lean.ipynb      # Lean4 (WSL) kernel - FRACTRAN natif (machine universelle de Conway, générateur de premiers)
# Lean-13 a Lean-13i — neuf carnets deplaces sous SciencesCalcul/Physique/InformationQuantique/ : Kochen-Specker, CHSH (Tsirelson, saturation, indeterminisme), libre arbitre, correlation de Bell du vide, CGLMP, maps PPT, jeux non locaux ; le lac conway_lean reste sous SciencesCalcul/Informatique/Automata/ — [README](../../SciencesCalcul/Physique/InformationQuantique/README.md)
├── Lean-14-Finiteness-Derivatives-Lean-Python.ipynb # Python kernel - dérivées symboliques de Brzozowski (finitude, matching linéaire)
├── Lean-14b-Finiteness-Lean.ipynb # Lean kernel - companion natif du lake finiteness_lean (7 déclarations citées)
# Noeuds/ — déplacée sous SciencesCalcul/Mathematiques/Noeuds/, avec son lac knot_lean : Conway/Piccirillo, invariants et companion formel — [README](../../SciencesCalcul/Mathematiques/Noeuds/README.md)
# Lean-20 (capstone et ses deux jumeaux) et Lean-33 — déplacés sous SciencesCalcul/Mathematiques/Analyse/ : digestion du travail formel de T. Tao (règle de chaîne, distance de Ruzsa) et espaces de Schwartz natifs (lake calibration_lean, module Calibration.Distribution) — [README](../../SciencesCalcul/Mathematiques/Analyse/README.md)
├── Lean-26-Munkres-Tribute-Lean.ipynb # Lean4 (WSL) kernel - hommage Munkres, cours 18.901 dans Mathlib (mathlib_examples, #check/#print axioms natifs)
├── Lean-27-EdgeColoring-Tutte-Lean.ipynb # Lean4 (WSL) kernel - coloration d'arêtes & Tutte (définitions SimpleGraph, Petersen exécutable, decide/eval)
├── Lean-28-Complex-Structure-S6-Python.ipynb # Python kernel - problème de Hopf sur S⁶ (digestion Engel + reproduction plby/HopfProblem piné, comparator double kernel)
├── Lean-36-Structures-Finies-MUH-Lean.ipynb # Lean4 (WSL) kernel - Annexe A de Tegmark : structures finies, encodage/complexité, C₃/C₂/NAND, Aut(S), frontière du décideur exhibée (lake tegmark_muh_lean, sans Mathlib)
├── Lean-37-Capstone-Serre100-Python.ipynb # Python kernel - escalier capstone vers la sous-série Serre 100 : entrée, démos, prérequis de la série distillations
├── Lean-29-Capstone-Langlands-Python.ipynb # Python kernel - escalier capstone vers la sous-série Langlands : la relation de Hecke de la table de Ramanujan au lac hecke_lean, et le pont Moonshine
├── Lean-21-Capstone-MIMO-Python.ipynb # Python kernel - escalier capstone vers la sous-série MIMO : table de routage des quatre carnets (MIMO-01..04), lac mimo_lean (13 .lean, 0 sorry mesuré par l'organe canonique), prérequis d'entrée, surface mesurée, écart 56/57 expliqué
├── Lean-42-Poincare-Conjecture-Python.ipynb # Python kernel - Pli 2 de l'EPIC #18205 : la conjecture de Poincaré comme problème de taille de preuve (une poignée de tactiques contre la clôture d'imports du paquet amont), graphe construit et non recopié, témoin PoincareChain.lean FR/EN
├── Lean-44-Trace-Frobenius-1728-Lean.ipynb # Lean4 (WSL) kernel - premier consommateur du lake mathlib_examples : trace de Frobenius de y² = x³ + x sur WeierstrassCurve.Affine.Point, identité ∑ x χ(x³ + x) et cas supersingulier, exemple p = 97 du manuscrit tranché (oracle97)
├── Lean-45-Specification-Executable-Interpreteur-Certifie-Lean-Python.ipynb # Python+Lean kernel - spécification exécutable d'un sous-ensemble de Python, copie générée PLV égale à PySem par preuve, refus du noyau sur optimisation fautive, test différentiel contre CPython
# VERIF-10 (ex-Lean-46) — descendu sous SciencesCalcul/Informatique/Verification/, avec son jumeau Rust (arbitrage ai-01 du 2026-12-30, #29623) — [VERIF-10-Conjecture-De-Vaught-Python](../../SciencesCalcul/Informatique/Verification/VERIF-10-Conjecture-De-Vaught-Python.ipynb)
├── Lean-47-Ultrafiltres-Tao-Sheydvasser-Python.ipynb # Python kernel - ultrafiltres : filtres d'un poset fini énumérés, topologie 2-adique, chaîne des extensions du filtre cofini, p-limite de Tao (2007) et dictature du vote, boîte noire et limites de ZF (Sheydvasser 2026), API Mathlib lue, faisabilité d'un carnet compagnon
├── Lean-48-MORPH-Compilateur-De-Proofs-Lean-Python.ipynb # Python kernel - MORPH : compilation d'un proof-sketch, vérification par le noyau Lean, décompilation déterministe, contre-exemple et lecture prudente de benchmarks recalculés
├── _run_lean_snippet.sh            # Helper WSL : run Lean snippet avec cache Mathlib
├── lean_runner.py                  # Module Python multi-backend
├── README.md
├── .env.example
├── Analyse/                       # Sous-série des formalisations d'analyse (Sendov, Tao Analysis I, PFR ×2, KLS) : [README](../../SciencesCalcul/Mathematiques/Analyse/README.md)
│   ├── ANALYSE-01-Sendov-Lean-Python.ipynb  # Conjecture de Sendov : énoncé, cas numériques, contexte de la preuve 2026
│   ├── ANALYSE-02-Tao-Lean-Python.ipynb     # Analysis I de Tao en lac Lean 4 (teorth/analysis) : architecture, lemmes emblématiques
│   ├── ANALYSE-03-PFR-Lean.ipynb            # Conjecture PFR (teorth/pfr) : méthode entropique, cosets F₂³, #check réels
│   ├── ANALYSE-04-PFR-Primitives-Python.ipynb # Les trois primitives de PFR et l'endroit où elles cessent de valoir (#12214)
│   ├── ANALYSE-05-KLS-Lean-Python.ipynb  # Conjecture KLS démontrée (BKL 2026) : lac local kls_lean, thin-shell Monte-Carlo, saturation 8n
│   ├── ANALYSE-09-Tuilage-Aperiodique-Python.ipynb  # Contre-exemple au pavage périodique 3D (openai/math 155) : exact-cover borne, rang des periodes
│   ├── ANALYSE-09-Tuilage-Aperiodique-Python_en.ipynb # Jumeau EN (code byte-identique)
│   ├── ANALYSE-14-Euler-Navier-Stokes-Python.ipynb # Reproduction pinée Euler/Navier-Stokes (openai/NavierStokesAndEuler, ex-Lean-31) : gates séparés, confinement, chronologie sourcée, GIFs animés
│   └── README.md
# Verif/ — déplacée sous SciencesCalcul/Informatique/Verification/, sous-série entière (VERIF-01..07 ; décision du 2026-12-26, lacs inchangés sous SymbolicAI) — [README](../../SciencesCalcul/Informatique/Verification/README.md)
# Geometry/ — déplacée sous SciencesCalcul/Mathematiques/Geometry/, avec son capstone d'entrée : sous-série géométrie formelle et automatisation des preuves, Wu, Ritt, DD+AR, lac companion — [README](../../SciencesCalcul/Mathematiques/Geometry/README.md)
# JeuDeLaVie/ — déplacée sous SciencesCalcul/Informatique/Automata/, avec son lac conway_lean : sous-série Jeu de la Vie comme modèle de calcul — échelle des témoins (règle, canons, Hashlife prouvé) — [README](../../SciencesCalcul/Informatique/Automata/README.md)
├── Grothendieck/                         # Sous-série hommage Grothendieck (hommages Grothendieck : tribut, atelier, companion ; catégories et séries formelles par Mathlib) — lakes [grothendieck_lean](../../SciencesCalcul/Mathematiques/Grothendieck/grothendieck_lean/README.md) et [formal_groups_lean](../../SciencesCalcul/Mathematiques/Grothendieck/formal_groups_lean/README.md) descendus sous Grothendieck/ : [README](../../SciencesCalcul/Mathematiques/Grothendieck/README.md)
│   ├── GROTH-01-Categories-Mathlib-Lean.ipynb # Lean4 (WSL) kernel - catégories, cribles et faisceaux par les modules du lake
│   ├── GROTH-02-Tribut-Python.ipynb # Python kernel - hommage Grothendieck (langage grothendieckien Mathlib)
│   ├── GROTH-03-Atelier-Python.ipynb # Python kernel - atelier pratique Grothendieck (compagnon grothendieck_lean)
│   ├── GROTH-04-Companion-Lean.ipynb # Lean4 (WSL) kernel - companion formel natif grothendieck_lean (modules visités par leurs énoncés)
│   ├── GROTH-05-MvPowerSeries-Lean.ipynb # Lean4 (WSL) kernel - séries formelles multivariées
│   ├── GROTH-06-FormalGroups-Lean.ipynb # Lean4 (WSL) kernel - groupes formels multivariés natifs (lake formal_groups_lean, modules Basic/Hom/Additive/Iterates)
│   ├── formal_groups_lean/         # Groupes formels multivariés (port de anthropics/fermats-last-theorem, Apache-2.0) - 0 sorry, Lake build ; companion GROTH-06
│   ├── grothendieck_lean/         # Grothendieck tribute workspace (0 sorry, Lake build)
│   └── README.md
├── Langlands/                     # Sous-série formes modulaires et ponts : [README](../../SciencesCalcul/Mathematiques/Langlands/README.md)
│   ├── LANGLANDS-01-formes-modulaires-sl2z-hecke-Python.ipynb
│   ├── LANGLANDS-02-monstrous-moonshine-invariant-j-Python.ipynb
│   ├── LANGLANDS-03-chaine-de-modularite-vers-fermat-Python.ipynb
│   ├── LANGLANDS-04-umbral-moonshine-reseaux-niemeier-Python.ipynb
│   ├── LANGLANDS-05-szpiro-pasten-2026-Python.ipynb
│   ├── 06-operateurs-de-hecke-natif.ipynb # Lean4 (WSL) kernel - opérateurs de Hecke T_p/U_p natifs (ex-Lean-29)
│   ├── hecke_lean/             # Opérateurs de Hecke T_p/U_p (port pédagogique de anthropics/fermats-last-theorem, Apache-2.0, toolchain pinée v4.33.0) - 0 sorry, Lake build ; companion du carnet 06
│   └── README.md
├── Serre100/                      # Sous-série distillations du centenaire Serre : [README](../../SciencesCalcul/Mathematiques/Serre100/README.md)
│   ├── SERRE-01-corps-finis-borne-hasse-Python.ipynb
│   ├── SERRE-02-valeurs-zeta-multiples-finies-Python.ipynb
│   ├── SERRE-03-cohomologie-cech-espaces-finis-Python.ipynb
│   ├── SERRE-04-lemme-yoneda-categories-finies-Python.ipynb
│   ├── SERRE-05-table-de-caracteres-Python.ipynb
│   ├── SERRE-06-bulles-minkowski-Python.ipynb
│   ├── SERRE-07-zeros-fonctions-l-gaps-gue-Python.ipynb
│   ├── SERRE-08-serre-dans-mathlib-Lean.ipynb
│   ├── SERRE-09-congruences-tau-lacunarite-delta-Python.ipynb
│   ├── serre100_lean/             # Lake Serre 100 (Hasse, MZV, Yoneda, caractères — modules FR + jumeaux _en)
│   └── README.md
├── MIMO/                          # Sous-série détection MIMO par flips (budget de descente, seuil 2·log N, converse natif) : [README](../../SciencesCalcul/Informatique/InformationTheory/README.md)
├── Galois/                         # Sous-série îlot : problème inverse de Galois (M₂₃ simple prouvé, f₁ degré 23 vérifié) — carnet GALOIS-03 + lake [galois_lean](../../SciencesCalcul/Mathematiques/Galois/galois_lean/README.md) : [README](../../SciencesCalcul/Mathematiques/Galois/README.md)
│   ├── MIMO-01-Descente-Budget-Lean-Python.ipynb # Python kernel - budget de descente (décroissance borne les flips, #12219)
│   ├── MIMO-02-Detection-Flips-Lean-Python.ipynb # Python kernel - détection MIMO par flips (seuil 2·log N, companion mimo_lean)
│   ├── MIMO-03-Converse-Native-Lean.ipynb # Lean4 (WSL) kernel - converse MIMO natif (NormTails, Hanson-Wright, #print axioms)
│   ├── MIMO-04-Capstone-Digestion-Python.ipynb # Python kernel - capstone : les énoncés exécutés à la main, surface du lac recomptée
│   └── README.md
├── assets/                        # Images des README de la série ([MANIFEST](assets/readme/MANIFEST.md))
├── scripts/                       # Helpers de maintenance de la série ([README](scripts/README.md), _archive/)
├── sensitivity_lean/               # Théorème de sensibilité (Huang 2019) + algèbre TPR (companions Lean-12/12b/12c) - 0 sorry 0 axiome, Lake build natif (jonction Mathlib)
├── finiteness_lean/                # Finitude des dérivées de Brzozowski (companion Lean-14) - 0 sorry, Lake build
├── knot_lean/                      # Knot theory workspace (théorie des nœuds, companion Lean-17a/b, sorries résiduels documentés, Lake build)
├── calibration_lean/               # Cibles de calibration du prouveur multi-agents (P1-P5) - 0 sorry, Lake build
├── formal_logic_lean/              # Logique formelle : Foundation piné + ProvabilityLogic (CONSUMER_PINNÉ) - 0 sorry, Lake build ; companion des notebooks Lean-3b/34/34b
├── mimo_lean/                      # Détection MIMO et borne converse Hanson-Wright (brique SLT empruntée à YuanheZ/lean-stat-learning-theory) - 0 sorry, Lake build ; compagnons MIMO (relation plusieurs-a-plusieurs avec les carnets de la sous-série, sans attribution exclusive a un seul notebook)
├── tegmark_muh_lean/               # Annexe A de Tegmark 2007 (arXiv:0704.0646) : structures finies, encodage, C₃/C₂/NAND, Aut(S), squelette décideur déclaré - **sans dépendance Mathlib**, 0 sorry, Lake build ; companion du notebook Lean-36
├── mathlib_examples/               # Smoke test Mathlib (ring/linarith/omega/rw, 4 buts) - 0 sorry, Lake build
├── agent_tests/                    # Prover daemon (autonomous Lean proof)
│   ├── multi_agent_proof.py        # CLI principal
│   ├── lean_server.py              # Serveur Lean LSP
│   └── prover/                     # Package prover (Microsoft Agent Framework)
│       ├── __init__.py             # Exports: MultiAgentSorryProver, AutonomousProver
│       ├── provers.py              # Multi-agent + Autonomous prover classes
│       ├── workflow.py             # WorkflowBuilder graph (4 agents)
│       ├── agents.py               # Agent factory (Search/Tactic/Critic/Coordinator)
│       ├── tools.py                # Per-agent tools (file ops, compile, tactics)
│       ├── state.py                # ProofState, SorryContext
│       ├── config.py               # Providers (z.ai GLM-5.1, local Qwen), demos
│       ├── instructions.py         # Agent system prompts
│       ├── lean_utils.py           # Sorry extraction, goal state, verification
│       ├── trace.py                # Conversation trace logger
│       └── vérifier.py             # Lean verification backend
├── examples/
│   ├── basic_logic.lean
│   ├── quantifiers.lean
│   ├── tactics_demo.lean
│   ├── mathlib_examples.lean
│   └── llm_assisted_proof.lean
└── tests/
    ├── test_leandojo_basic.py      # Tests rapides (sans tracing)
    ├── test_leandojo_repos.py      # Tests complets sur repos
    └── test_wsl_lean4_jupyter.py   # Tests backend WSL
```

## Prover daemon

Le package `agent_tests/prover/` implémente un prouveur autonome Lean 4 utilisant le Microsoft Agent Framework.

### Architecture

4 agents spécialisés dans un workflow conditionnel :

1. **SearchAgent** : analyse le contexte, détecte les sorry, identifie les helpers
2. **TacticAgent** : génère des tactiques de preuve (avec outils de compilation)
3. **VerifyExecutor** : vérifie les tactiques via `lake build` (non-LLM)
4. **CriticAgent** : analyse les erreurs et route vers le bon agent

### Usage

```bash
# Prouver un sorry dans un fichier .lean
python agent_tests/multi_agent_proof.py --lean path/to/File.lean --sorry-line 128

# Mode autonome (1 agent avec tous les outils)
python agent_tests/multi_agent_proof.py --lean path/to/File.lean --mode autonomous

# Mode multi-agent (4 agents spécialisés)
python agent_tests/multi_agent_proof.py --lean path/to/File.lean --mode multi

# Batch sur des demos
python agent_tests/multi_agent_proof.py --batch --demos 1,2,3
```

### Configuration

Le fichier `.env` dans `agent_tests/` ou le répertoire parent configure :
- `ZAI_API_KEY` : clé API z.ai pour GLM-5.1 (raisonnement)
- `ZAI_BASE_URL` : endpoint API z.ai
- `LEAN_PROJECT_DIR` : répertoire du projet Lean (pour `lake build`)

## Connections cross-séries

Les concepts de vérification formelle et de preuve assistée par LLM présentés dans cette série se retrouvent dans d'autres séries du curriculum :

### Lean et Théorie des Jeux (GameTheory)

Les notebooks GameTheory side tracks (16b-16f) formalisent en Lean 4 des résultats fondamentaux de théorie des jeux et de choix social :

| résultat | Fichier Lean | Notebook GameTheory | Statut |
|----------|-------------|---------------------|--------|
| théorème d'Arrow (impossibilité) | `GameTheory/SocialChoice/social_choice_core_lean/SocialChoice/Arrow.lean` | 16d | 0 sorry (Geanakoplos 2005) |
| théorème de Sen (libéralisme) | `GameTheory/SocialChoice/social_choice_core_lean/SocialChoice/Sen.lean` | 16e | 0 sorry (bidirectionnel) |
| Valeur de Shapley | `game_theory_lean/CooperativeGames/Shapley.lean` | 16b | 0 sorry (caractérisation + unicité ; Banzhaf #4011/#4037/#4130 ; lake `cooperative_games_lean/` supprimé post-#4365, contenu absorbé) |
| Modèles de vote (Banks, STV) | `GameTheory/SocialChoice/social_choice_core_lean/SocialChoice/Voting.lean` | 16f | 0 sorry |
| Gale-Shapley (stable marriage) | `game_theory_lean/StableMarriage/GaleShapley.lean` | (pas de notebook dédié) | 0 sorry. `gale_shapley_stable`, `gale_shapley_man_optimal` (via `exists_isManOptimal`, `Lattice.lean`) et `gale_shapley_woman_pessimal` prouvés. |

Le notebook Lean-5 (tactiques) et Lean-6 (Mathlib) sont des prérequis directs pour les side tracks Lean de GameTheory.

Un carnet de la série voisine lit, lui, une **formalisation publiée** en Lean 4 : [GameTheory-02f — Apt et Zvesper, formalisation publiée](../../GameTheory/GameTheory-02f-Lean-Apt-Zvesper-Formalisation-Publiee-Lean.ipynb) exécute dans un kernel Lean réel le théorème 1 d'Apt et Zvesper (arXiv:1010.5595) du paquet `arxiv-1010-5595` de *formal-papers*, et montre où la formalisation s'écarte du papier — un cas limite que le papier autorise, qu'une garde prouvée nécessaire répare.

### Lean et SmartContracts

La vérification formelle en Lean (type theory, Curry-Howard) est conceptuellement liée à la vérification formelle des smart contracts :

- **SC-14 Formal Verification** : Certora/SMTChecker vs. Lean -- la même idée de preuve mathématique de correction, mais sur des cibles différentes (Solidity vs. mathématiques). Les méthodes différent : SMT solving (automatique, borné) vs. tactiques interactives (expressif, guidable).
- **SC-11 LLM-Assisted Contracts** : Le même paradigme d'assistance LLM que les notebooks Lean-7/8/9, appliqué à la génération de smart contracts au lieu de preuves.
- **SC-17 E2E Vérifiable Voting** : Les résultats de `Voting.lean` (théorème du median voter, propriétés Banks/STV) éclairent les propriétés théoriques des systèmes de vote vérifiable.

### Lean et Théorie des Nœuds

Le notebook Lean-17b (Invariants de Nœuds) est le pendant pédagogique du projet formel `knot_lean/` : les invariants introduits en cours (PD-codes, mouvements de Reidemeister, tricolorabilité de Fox) y sont portés en Lean 4, avec un accent sur le théorème de transfert -- la tricolorabilité est préservée par un twist R1 connecté.

| résultat | Fichier Lean | Notebook | Statut |
|----------|-------------|----------|--------|
| Transfert forward (R1 connecté préserve la tricolorabilité) | `knot_lean/Knots/Invariant.lean` | 17b | 0 sorry (#3000, sorry-free) |
| Transfert backward (partiel) | `knot_lean/Knots/Invariant.lean` | 17b | Path B shipped (#3003/#4035) : invariant de Fox classique restauré (arc-égalité c₂=c₄) + pont GF(3) `triColorFoxCondition_iff_sum_mod_three` prouvé ; `num` prouvé #3163 ; 2 résiduels §9.1 (fox/col all-distinct) OPEN research-HOLD (BG-prover #2874) |
| Tricolorabilité du noeud de Conway (11n34) | `knot_lean/Knots/Conway.lean` | 17a | scaffolding |
| Théorème d'invariance par Reidemeister (PL topology) | `knot_lean/Knots/Reidemeister.lean` | 17b | 2 sorry (out-of-scope PL) |

Le notebook Lean-17a donne le contexte historique (noeud de Conway, slice-genre, preuve de Piccirillo 2020) qui motive le formalisme. Voir [LEAN_INVENTORY.md](../../GameTheory/LEAN_INVENTORY.md) pour l'état détaillé par module.

### Lecture transversale

[La mer qui monte](../../../docs/cadrage/grothendieckian-lens.md) : une grille de lecture grothendieckienne du dépôt (changement de représentation, certification A/B/C).

## FAQ

### Le kernel lean4-wsl ne démarre pas (timeout après 60s)

**Cause** : le wrapper Python (`~/.lean4-kernel-wrapper.py`) ne trouve pas le venv Lean ou le REPL. vérifier :

```bash
# Dans WSL
test -f ~/.lean4-venv/bin/python3 && echo "venv OK" || echo "venv MISSING"
test -f ~/.elan/bin/repl && echo "repl OK" || echo "repl MISSING"
test -d ~/lean-projects/notebook_context && echo "context OK" || echo "context MISSING"
```

Si un élément manque, relancer le setup : `bash MyIA.AI.Notebooks/GameTheory/scripts/setup_wsl_lean4.sh`. Si le kernel.json pointe vers l'ancien wrapper bash (`~/lean4-jupyter-wrapper.sh`), le mettre à jour pour pointer vers `~/.lean4-kernel-wrapper.py` (incident 2026-05-27).

### `lake build` échoue avec des erreurs Mathlib inattendues

**Cause fréquente** : la toolchain Lean locale est désynchronisée du `lean-toolchain` du projet. Lean 4 évolue rapidement et Mathlib suit.

```bash
# vérifier la toolchain requise par le projet
cat lean-toolchain    # ex: leanprover/lean4:v4.x.0

# vérifier la toolchain installée
elan show

# Forcer la réinstallation de la bonne version
elan toolchain install leanprover/lean4:v4.x.0
lake exe cache get    # Télécharger les artifacts Mathlib précompilés
lake build            # Doit passer
```

### Comment installer Lean 4 sous Windows ?

Lean 4 ne tourne pas nativement sous Windows pour les notebooks. La configuration recommandée utilise **WSL 2 (Ubuntu)** :

1. `wsl --install -d Ubuntu` (si pas encore fait)
2. Dans WSL : `curl https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh -sSf | sh`
3. `elan default leanprover/lean4:stable`
4. Installer le kernel Jupyter via `GameTheory/scripts/setup_wsl_lean4.sh` (crée le venv, le wrapper, et enregistre le kernel)

Le notebook [Lean-01-Setup-Lean-Python](Lean-01-Setup-Lean-Python.ipynb) guide l'installation complète et vérifie chaque composant.

### Comment lire les erreurs `type mismatch` ?

Lean 4 signale `type mismatch` quand le type attendu et le type fourni ne coïncident pas. Les causes les plus fréquentes :

- **Universe level** : `Type u` vs `Type` — ajouter `universe u` ou utiliser `Sort _`.
- **Implicit arguments** : Lean ne peut pas inférer un argument implicite. Essayer `@nom_fonction` pour rendre tous les arguments explicites.
- **Definitional equality** : `Nat` vs `Int`, `List` vs `Array` — utiliser les conversions explicites (`Int.ofNat`, `List.toArray`).
- **Motive mismatch** dans `induction`/`cases` : le motif (motive) ne généralise pas correctement. Essayer `generalizing h` ou restructurer le but avec `have` avant l'induction.

### `sorry` dans un notebook pédagogique, c'est grave ?

**Non** dans les cellules d'exercice (stub pour l'étudiant). **Oui** dans le code de production (preuves formelles). La convention CoursIA :

- Cellules d'exercice : `sorry` = placeholder étudiant, normal et attendu.
- Preuves certifiées (ex: `SciencesCalcul/Informatique/Automata/conway_lean/`, `SciencesCalcul/Mathematiques/Grothendieck/grothendieck_lean/`, `game_theory_lean/`) : `sorry` = axiome implicite = trou dans la chaîne de certification. Le compteur `grep -c sorry` est suivi par les agents du dépôt.

Voir [LEAN_INVENTORY.md](../../GameTheory/LEAN_INVENTORY.md) pour l'état détaillé des preuves par module.

### Quelle est la différence entre Lean-17a et Lean-17b ?

Les deux notebooks couvrent la théorie des nœuds sous des angles complémentaires :

- **Lean-17a (Conway, les nœuds et la preuve de Piccirillo)** : hommage narratif. Le contexte mathématique et historique -- le noeud de Conway (11n34), le slice-genre, le nombre de dénouement, et la preuve de Piccirillo (2020) que le noeud de Conway n'est pas slice. Aucun exercice : c'est une lecture.
- **Lean-17b (Invariants de Nœuds)** : atelier pratique et companion du projet formel `knot_lean/`. On y manipule les PD-codes, les mouvements de Reidemeister et la tricolorabilité de Fox, avec des exercices de calcul et de vérification d'invariants.

Lean-17a donne le *pourquoi* (motivation historique) ; Lean-17b donne le *comment* (calcul des invariants, port formel).

## Conclusion / Prochaines étapes

### Ce que vous avez appris

Lean n'est pas un langage de programmation de plus : c'est le point où **le code devient une preuve**. En parcourant cette série, vous avez traversé le spectre de la vérification formelle :

- **Les fondations** (Lean-1 Setup à Lean-6) : installer l'outil, manipuler les types dépendants, comprendre l'isomorphisme de Curry-Howard — un programme *est* une preuve, un type *est* une proposition.
- **Prouver en pratique** (Lean-7 à Lean-12) : tactiques, lemmes, induction, l'art de *réduire* un énoncé jusqu'à ce que `rfl` ou `decide` le closent. Vous avez vu qu'une preuve formelle n'est pas une invention — c'est un dialogue avec un vérificateur qui n'accepte rien sur confiance.
- **Les mathématiques vivantes** (l'îlot GROTH et Lean-16 à Lean-17b) : Game of Life (Hashlife), théorie des jeux sociaux (Arrow, Sen, Shapley), topologie (Grothendieck), théorie des nœuds (Piccirillo, tricolorabilité de Fox). Chaque domaine porté en Lean devient une *certification* — le `sorry` résiduel y est tracé comme une dette, pas caché.

### Prochaines étapes

- **Poussez un port jusqu'au bout** : le projet [`knot_lean/`](../../SciencesCalcul/Mathematiques/Noeuds/knot_lean/) est le companion formel de Lean-17b. Les invariants de nœuds (PD-codes, Reidemeister, Fox) y sont portés avec quelques `sorry` résiduels documentés — un terrain concret où une preuve formelle est *en cours*, pas achevée.
- **Croisez avec la théorie des jeux** : les résultats formels d'Arrow/Sen/Shapley/Voting (notebooks 16b-16f) rencontrent la série **[GameTheory](../../GameTheory/)** — où le choix social est étudié à la fois formellement et computationnellement.
- **Appliquez au monde réel** : la vérification formelle n'est pas qu'abstraite. La série **[SmartContracts](../SmartContracts/)** (SC-14) applique les mêmes principes aux smart contracts — SMT solvers automatiques bornés d'un côté, Lean interactif expressif de l'autre, même ambition : certifier la correction d'un programme exécuté.
- **Élargissez au Web Sémantique** : les shapes SHACL sont des invariants sur les données, analogues aux spécifications Lean. La série **[SemanticWeb](../SemanticWeb/)** (SW-7 OWL, SW-8 SHACL) explore une autre face de la certification — valider la cohérence d'une base de connaissances plutôt que prouver un théorème.
- **Relisez la série sous l'angle de la certification** : la [Lecture transversale](#lecture-transversale) relie ce geste — *certifier par changement de représentation* — à l'ensemble du dépôt CoursIA.

### Le fil rouge

Le titre annonce un solveur mathématique et de la vérification formelle. Mais le geste que cette série enseigne est plus profond : **ne rien laisser sur confiance**. Un `theorem` en Lean n'est pas une affirmation, c'est un objet vérifié mécaniquement ; un `sorry` n'est pas un raccourci, c'est un trou dans la chaîne de certification que l'on trace explicitement. Les domaines changent (topologie, choix social, nœuds, cellular automata), les tactiques changent (`induction`, `native_decide`, `aesop`), mais l'exigence reste — *prouver, pas supposer*. C'est elle que vous emportez au-delà de cette série.

---

## Licence

Voir la licence du repository principal.
