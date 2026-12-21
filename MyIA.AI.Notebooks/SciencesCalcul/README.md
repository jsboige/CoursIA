---
pagetitle: "Sciences et calcul"
---

[← Parcours de notebooks](../README.md)

# Sciences et calcul

Comment passer d'une question scientifique à un calcul que l'on peut contrôler ? Ce parcours rassemble six portes d'entrée : les mathématiques construisent des objets et des méthodes ; la physique et la biologie proposent des modèles de phénomènes ; les sciences de l'information étudient ce qu'une machine peut représenter, transmettre et calculer ; le droit apporte des règles écrites, dont la formalisation mesure ce que la mécanisation peut trouver — et ce qu'elle ne peut pas décider ; la géographie transforme la carte en calcul contrôlé, en mesurant ce que chaque projection déforme. Les disciplines restent distinctes : un calcul exact, une simulation et une preuve ne répondent pas nécessairement à la même question.

## Comment lire ce README

Choisissez une discipline et ouvrez sa première étape. Les parcours sont indépendants : revenez ensuite aux rapprochements proposés dans les approfondissements. La [carte Sciences et calcul](index.qmd) présente les six entrées et leurs prérequis.

## Choisir son entrée

| Parcours | Ce qu'on y apprend | Prérequis | Première étape |
|---|---|---|---|
| **Mathématiques** | Objets et structures : l'énoncé exact d'un problème, sa solution fermée, et ce qu'une preuve ajoute au calcul. Le [parcours de mathématiques](Mathematiques/README.md) va du résidu fractionnaire et des séries de Ramanujan à l’algèbre linéaire et à la géométrie. SymPy fournit les outils du calcul exact. | Dérivées et intégration ; Python pour les exemples numériques. | L'outil d'abord : la [série SymPy](../SymbolicAI/SymPy/README.md), dont l'étape sur [l'équation différentielle linéaire](../SymbolicAI/SymPy/SymPy-05-Equation-Differentielle-Lineaire-Python.ipynb) obtient une forme close, la contrôle et mesure l'écart d'un solveur ; le [triangle scalaire](Physique/Integrales/Integrales-01-Triangle-Scalaire-Python.ipynb) présente les intégrales par plusieurs voies de calcul. |
| **Physique** | Lois de conservation, symétries, intégrales et information quantique : confronter un modèle à un calcul et à ses limites. | Python et calcul différentiel pour débuter ; algèbre linéaire ou mécanique selon la branche. | [Parcours Physique](Physique/README.md), puis [équation de Burgers et volumes finis](Physique/Numerique/Numerique-01-Burgers-Volumes-Finis-Python.ipynb). |
| **Biologie** | Croissance des populations, épidémies et structures moléculaires : contrôler un modèle du vivant par une référence indépendante. | Python et équations différentielles pour les dynamiques ; géométrie spatiale pour les structures. | [Bio & Médecine](Biologie/README.md), puis [populations et épidémies](Biologie/Dynamiques/Dynamiques-01-Populations-et-Epidemies-Python.ipynb). |
| **Information et calcul** | Entropie, compression, canaux bruités, automates et complexité : mesurer l'information et le coût des opérations. | Python et probabilités élémentaires pour l'entrée par l'entropie. | [Information et calcul](Informatique/README.md), puis [entropie et information mutuelle](Informatique/InformationTheory/InformationTheory-01-Entropie-Et-Information-Mutuelle-Python.ipynb). |
| **Droit** | Règles écrites traduites en hypothèses déclarées : frontières de conformité, chaînes maximales et témoins — et la frontière où l'interprétation, qui n'est pas un calcul, commence. | Python et logique élémentaire. | [Droit](Droit/README.md), pilote de la recette [#29888](https://github.com/jsboige/CoursIA/issues/29888), puis [successions de CDD, recherche bornée](Droit/Droit-01-Successions-CDD-Recherche-Bornee-Python.ipynb). |
| **Géographie** | La carte comme calcul contrôlé : projections et systèmes de référence, déformations mesurées (aires, distances, simplification) sur des contours administratifs réels. | Python et géométrie élémentaire. | [Géographie](Geographie/README.md), puis [projections et systèmes de référence](Geographie/SIG-01-Projections-Systemes-Reference-Python.ipynb). |

### Comment une molécule se replie-t-elle ?

La série [Structures](Biologie/Structures/README.md) part de la géométrie des protéines et aboutit au dénombrement des repliements possibles d’un ARN circulaire. À chaque étape, une contrainte réduit l’ensemble des formes. Pour savoir si elle suffit à choisir une structure, il faut aussi compter ce qui reste.

1. **Géométrie d’une hélice.** Dans les [liaisons hydrogène du squelette protéique](Biologie/Structures/Structures-01-Liaisons-Hydrogene-Squelette-Proteique-Python.ipynb), les distances puis les angles sélectionnent des régions sur la carte des couples d’angles dièdres. Les 154 cases retenues se partagent également entre deux régions en miroir. Une torsion signée permet de distinguer les orientations.
2. **Énergie d’une chaîne sur un réseau carré.** Le [modèle hydrophobe et polaire](Biologie/Structures/Structures-02-Repliement-Reseau-Energie-Isoperimetrie-Python.ipynb) énumère les conformations, borne le nombre de contacts et étudie la marche qui cherche le minimum. Pour des chaînes de longueur douze, 87 séquences sur 4 096 présentent un pli optimal unique dans ce modèle. Pour retrouver ce nombre, il faut préciser quelles conformations désignent le même pli.
3. **Appariements de l’ARN.** Le [calcul sur le cercle](Biologie/Structures/Structures-03-ARN-Circulaire-Repliement-Paires-Python.ipynb) confronte dénombrement et programmation linéaire en nombres entiers. Sur les 512 séquences de neuf bases de l’alphabet binaire étudié, 510 admettent au moins une paire. Parmi ces 510, aucune n’a un optimum unique. Toutes les paires autorisées valent un point. Pour prédire un repliement par énergie minimale, il faudrait changer le critère lui-même.

Le parcours mobilise géométrie dans l’espace, graphes, optimisation combinatoire et probabilités. Pour travailler la modélisation, rapprochez-le des [contraintes de Search](../Search/Part2-CSP/README.md) et des [solveurs SMT](../SymbolicAI/SMT/README.md).

Le [parcours de biologie](Biologie/README.md) change ensuite d’échelle. Une séquence permet de chercher l’alignement qui raconte le mieux une parenté ou le motif qui signale une région particulière. La dynamique d’un neurone demande de suivre une tension dans le temps. En passant à une population, on peut étudier les motifs d’activité, puis l’information échangée entre deux régions. Avant de donner un sens physiologique à une mesure de complexité du signal, les carnets l’étalonnent sur des signaux dont on connaît le mode de fabrication.

## Approfondissements — relier les parcours

Une équation différentielle relie les dynamiques de population aux modèles physiques : les carnets invitent à comparer une solution de référence et une approximation, sans confondre accord numérique et preuve générale. L'information fournit une autre perspective sur les mêmes questions de représentation et de mesure ; les applications quantiques relient notamment algèbre linéaire, physique et théorie de l'information.

Les six parcours vivent désormais sous ce hub, chacun dans son dossier ; seules les séries d'outils restent à leur emplacement. Les preuves Lean restent dans leurs séries et sont reliées depuis les sujets qu'elles éclairent, sans déplacement de leurs bibliothèques.

Le calcul exact a sa série d'outil dans la famille SymbolicAI : [SymPy](../SymbolicAI/SymPy/README.md) apprend à construire, transformer et résoudre des expressions, puis à passer au numérique et à lire une preuve. Les carnets de ce hub s'en servent ; ils n'enseignent pas l'outil.

### Que signifie une distance sur une carte d’accès aux soins ?

Dans [l’étude de localisation des équipements en Corse](Geographie/SIG-03-Accessibilite-Equipements-Localisation-Python.ipynb), après regroupement par commune pour le calcul de localisation, la population située à moins de 30 km d’une maternité représente **77,37 %** selon le modèle géométrique et **67,79 %** avec les distances routières du fichier. Gardez les sites fixes pour expliquer cet écart. Puis gardez la distance fixe et changez l’objectif. Réduire la distance moyenne favorise-t-il les mêmes communes que faire passer davantage d’habitants sous le seuil ?

Le scénario qui ajoute trois sites atteint 99,73 % de couverture **dans le modèle géométrique**. Une estimation routière pour ces sites hypothétiques demanderait de nouveaux trajets. La distinction vaut aussi en [droit du travail](Droit/Droit-01-Successions-CDD-Recherche-Bornee-Python.ipynb). Une chaîne de contrats conforme aux contraintes encodées fournit un exemple dans le domaine exploré. Son interprétation juridique suppose de revenir aux textes et aux hypothèses retenues.

### Vérifier une approximation ou une identité

Pour une première comparaison, [la série de Ramanujan pour 1/π](Mathematiques/Mathematiques-02-Ramanujan-Series-Pi-Python.ipynb) permet de compter les chiffres gagnés à chaque terme. Dans [les volumes finis pour l’équation de Burgers](Physique/Numerique/Numerique-01-Burgers-Volumes-Finis-Python.ipynb), suivez ce qui entre et sort de chaque cellule. Deux cellules voisines doivent compter leur flux commun avec des signes opposés. En [géométrie](Mathematiques/Geometry/Geometry-05-Pont-Formel-Python.ipynb), le lecteur peut remultiplier un certificat algébrique puis retrouver les hypothèses dans l’énoncé Lean. Selon le problème, on contrôle ainsi une erreur, une conservation ou une identité.

### Droit — quelle suite de contrats la règle autorise-t-elle ?

Le [parcours de droit](Droit/README.md) commence par la succession de contrats à durée déterminée. Sur un même calendrier, il faut poser deux questions. Le motif autorise-t-il à enchaîner les contrats ? Dispense-t-il aussi du délai de carence ? Le pilote en [Python](Droit/Droit-01-Successions-CDD-Recherche-Bornee-Python.ipynb) et son jumeau C# permettent de conserver les dates et de changer seulement l’interprétation de l’exception. Dans l’exemple du remplacement après un contrat de six jours, le paramétrage conduit à zéro ou deux jours de carence.

Le passage d’une paire de contrats au calendrier entier transforme ce travail de lecture en recherche bornée. Énumérez les chaînes possibles sur un petit horizon. Une chaîne réalisable donne un minimum de ce que l’on sait loger dans l’horizon. L’exclusion de toutes les chaînes plus longues en établit la maximalité. La conclusion porte sur les hypothèses juridiques déclarées et la période explorée. Elle ne tranche pas à elle seule la lecture du texte de droit.

### Géographie — de la coordonnée à la décision d’implantation

Avant de comparer des implantations, [les systèmes de référence](Geographie/SIG-01-Projections-Systemes-Reference-Python.ipynb) permettent de retrouver les coordonnées d’un lieu après projection. [Le changement d’unité territoriale](Geographie/SIG-02-Vecteur-Jointure-Choroplethe-Python.ipynb) étudie les écarts produits par l’agrégation. Revenez alors à l’accès aux maternités avec deux objectifs. Réduire la distance moyenne favorise les gains sur les trajets nombreux. Accroître la population située sous un seuil valorise les déplacements qui franchissent cette limite. Sur les exemples du carnet, le meilleur site isolé ne fait plus partie des solutions optimales obtenues avec plusieurs sites. On comprend ainsi pourquoi il faut réexaminer l’ensemble du réseau quand le budget change.

### Quelle quantité la méthode numérique doit-elle conserver ?

Dans le [cours de physique](Physique/README.md), la propagation d’une onde donne une raison de diviser l’espace en cellules. Ce qui sort d’une cellule par une face entre dans la suivante. Pour la loi de Burgers sans viscosité, vérifiez ce bilan puis observez la formation d’un choc. Un schéma plus précis dans les régions lisses peut perdre cet avantage au voisinage de la discontinuité.

Les [réseaux informés par la physique](Physique/PhysiqueML/PhysiqueML-06-PINN-Forward-Python.ipynb) reprennent Burgers avec viscosité. Le terme diffusif change la solution attendue. La référence de Cole–Hopf permet de comparer, pour cette même équation, le calcul du réseau et celui du solveur classique. En [problème inverse](Physique/PhysiqueML/PhysiqueML-07-PINN-Inverse-Python.ipynb), l’observation est donnée et l’on cherche le paramètre qui pourrait l’expliquer. Avec [l’assimilation de données](Physique/PhysiqueML/PhysiqueML-11-EnKF-Lorenz96-Python.ipynb), les mesures arrivent successivement et corrigent la trajectoire prévue.

### De l’observation au fichier

Entre le signal du capteur et la figure publiée, [l’informatique](Informatique/README.md) étudie ce que la représentation permet de conserver. Un code de compression exploite les régularités des données. Un code correcteur ajoute au contraire de la redondance pour que le lecteur retrouve un message malgré les erreurs de transmission. Pour distinguer ces deux usages, suivez le même message jusqu’à sa relecture, notez sa longueur après chaque opération et indiquez à quelles étapes la reconstruction exacte est exigée.

On retrouve une question de représentation dans les deux autres disciplines. En [géographie](Geographie/README.md), le calcul sur les carreaux habités donne, au seuil de 30 km, 76,98 % à vol d’oiseau et 67,71 % par la route. Regrouper les observations par commune avant de comparer les implantations conduit aux valeurs de départ citées plus haut. En [droit](Droit/README.md), décider si la date de fin désigne le dernier jour travaillé ou le premier jour libre peut déplacer une frontière d’admissibilité. Pour pouvoir discuter le résultat, il faut conserver les unités, les conventions et la règle de passage du document au modèle.

## Lean appliqué — apprendre Lean, ou apprendre un sujet avec Lean

Parmi les carnets Lean du dépôt, deux familles se distinguent : ceux qui enseignent **Lean lui-même** — installation, types dépendants, propositions, quantificateurs, tactiques, Mathlib, intégration d'un assistant, agents de preuve — et ceux qui **mettent Lean au service d'un sujet** : les nœuds, une fonction de Riemann, un théorème de Serre, une stratégie de jeu. Cette section donne l'entrée de chaque famille, pour que le lecteur arrive au bon carnet.

### Apprendre Lean

L'arc d'apprentissage de Lean, dans l'ordre :

1. [Lean-01-Setup-Lean](../SymbolicAI/Lean/Lean-01-Setup-Lean-Python.ipynb)
2. [Lean-02-Dependent-Types-Lean](../SymbolicAI/Lean/Lean-02-Dependent-Types-Lean.ipynb)
3. [Lean-03-Propositions-Proofs-Lean](../SymbolicAI/Lean/Lean-03-Propositions-Proofs-Lean.ipynb)
4. [Lean-04-Quantifiers-Lean](../SymbolicAI/Lean/Lean-04-Quantifiers-Lean.ipynb)
5. [Lean-05-Tactics-Lean](../SymbolicAI/Lean/Lean-05-Tactics-Lean.ipynb)
6. [Lean-06-Mathlib-Essentials-Lean](../SymbolicAI/Lean/Lean-06-Mathlib-Essentials-Lean.ipynb)
7. [Lean-07-LLM-Integration-Lean-Python](../SymbolicAI/Lean/Lean-07-LLM-Integration-Lean-Python.ipynb)
8. [Lean-07b-Examples-Python](../SymbolicAI/Lean/Lean-07b-Examples-Python.ipynb)
9. [Lean-08-Agentic-Proving-Python](../SymbolicAI/Lean/Lean-08-Agentic-Proving-Python.ipynb)
10. [Lean-09-SK-Multi-Agents-Lean-Python](../SymbolicAI/Lean/Lean-09-SK-Multi-Agents-Lean-Python.ipynb)
11. [Lean-10-LeanDojo](../SymbolicAI/Lean/Lean-10-LeanDojo.ipynb)
12. [Lean-10b-LeanDojo-v2-Pantograph-Lean-Python](../SymbolicAI/Lean/Lean-10b-LeanDojo-v2-Pantograph-Lean-Python.ipynb)
13. [VERIF-01-Confiance-Preuves-Lean](../SymbolicAI/Lean/VERIF/VERIF-01-Confiance-Preuves-Lean.ipynb)

### Apprendre un sujet avec Lean

Par série, un carnet où Lean sert un sujet :

- **Nœuds** — [KNOTS-05-Dynamique-Tresses-CSharp](../SymbolicAI/Lean/Noeuds/KNOTS-05-Dynamique-Tresses-CSharp.ipynb)
- **Riemann 200** — [08-riemann-mapping](Mathematiques/Riemann200/08-riemann-mapping.ipynb)
- **Serre 100** — [25-groupe-galois-calcule](../SymbolicAI/Lean/Serre100/25-groupe-galois-calcule.ipynb)
- **Grothendieck** — [GROTH-01-Categories-Mathlib-Lean](../SymbolicAI/Lean/Grothendieck/GROTH-01-Categories-Mathlib-Lean.ipynb)
- **Langlands** — [02-monstrous-moonshine-invariant-j](Mathematiques/Langlands/02-monstrous-moonshine-invariant-j.ipynb)
- **Analyse** — [ANALYSE-13-Smoothing-Local-Kakeya](../SymbolicAI/Lean/Analyse/ANALYSE-13-Smoothing-Local-Kakeya.ipynb) · [ANALYSE-14-Euler-Navier-Stokes-Python](../SymbolicAI/Lean/Analyse/ANALYSE-14-Euler-Navier-Stokes-Python.ipynb)
- **Géométrie** — [Geometry-05-Pont-Formel-Python](Mathematiques/Geometry/Geometry-05-Pont-Formel-Python.ipynb)
- **Jeu de la vie** — [GOL-04-Canons](../SymbolicAI/Lean/JeuDeLaVie/GOL-04-Canons.ipynb)
- **Galois** — [GALOIS-03-Probleme-Inverse-M23-Python](Mathematiques/Galois/GALOIS-03-Probleme-Inverse-M23-Python.ipynb)
- **Théorie des jeux** — [GameTheory-08b-Lean-CombinatorialGames-Lean](../GameTheory/GameTheory-08b-Lean-CombinatorialGames-Lean.ipynb)
- **Théorie de la décision** — [DecInfer-01c-Coherence-Lean](../Probas/DecisionTheory/DecInfer/DecInfer-01c-Coherence-Lean.ipynb)
- **Planification** — [Planners-05b-Lean-Relaxation-Lean](../SymbolicAI/Planners/02-Classical/Planners-05b-Lean-Relaxation-Lean.ipynb)

### À la frontière des deux

Quelques carnets mêlent l'outillage et un sujet — capstones, ateliers, compagnons formels :

- [ANALYSE-11-Synthese-Transverse-Digestions-Python](../SymbolicAI/Lean/Analyse/ANALYSE-11-Synthese-Transverse-Digestions-Python.ipynb) — une synthèse de l'outillage qui porte les sujets digérés
- [GROTH-03-Atelier-Python](../SymbolicAI/Lean/Grothendieck/GROTH-03-Atelier-Python.ipynb) — un atelier pratique sur un sujet
- [GROTH-04-Companion-Lean](../SymbolicAI/Lean/Grothendieck/GROTH-04-Companion-Lean.ipynb) — le compagnon formel d'un atelier
- [Lean-20-Capstone-Digestions-Tao-Python](../SymbolicAI/Lean/Lean-20-Capstone-Digestions-Tao-Python.ipynb) — un capstone qui digère un travail formel
- [Lean-20-Capstone-Digestions-Tao-CSharp](../SymbolicAI/Lean/Lean-20-Capstone-Digestions-Tao-CSharp.ipynb) — le même capstone, en C#
- [Lean-37-Capstone-Serre100](../SymbolicAI/Lean/Lean-37-Capstone-Serre100.ipynb) — le capstone d'une sous-série
- [VERIF-04-Calibration-Lean](../SymbolicAI/Lean/VERIF/VERIF-04-Calibration-Lean.ipynb) — la calibration de la confiance dans les preuves, appliquée à un sujet

### Comment entrer dans la carte mathématique ?

Le [guide de mathématiques](Mathematiques/README.md) permet de choisir d’abord un objet. Prenez par exemple les racines d’un polynôme. Apprendre à les permuter conduit à la notion de groupe. Demander quelles opérations ces permutations préservent mène aux automorphismes de corps. Fixer certaines quantités permet alors de distinguer des sous-groupes. C’est le fil qui unit les trois premières entrées de la carte.

Deux autres lectures sont possibles. En partant d’une transformation géométrique, suivez sa matrice vers l’algèbre linéaire et ce qu’elle préserve vers la géométrie ou la topologie. En partant d’une suite d’approximations, demandez à l’analyse de contrôler l’erreur, puis à la théorie des nombres de préciser ce qu’il est possible d’approcher par des rationnels. À chaque étape, la carte distingue le calcul qui donne un exemple, le résultat général qui l’explique et les connaissances qu’un carnet de recherche suppose déjà acquises.

## Carte des théories

Cette carte porte sur neuf théories présentes dans les sous-séries mathématiques sous `MyIA.AI.Notebooks/SymbolicAI/Lean/` : elle lit les sujets, et ne reprend pas l'ordre du tutoriel Lean. Un **palier occupé** contient un carnet qui expose ou applique effectivement la notion ; un objet seulement rencontré dans une preuve ne suffit pas à occuper un palier. Un **palier vide** nomme une première notion ou une étape intermédiaire sans carnet dédié. Les carnets d'hommage et les digestions de recherche servent d'illustrations ou de sommets, non de rampe d'accès à toute la théorie.

La numérotation des paliers est celle de la structure proposée : `P0` désigne la première notion, `P1` et `P2` les montées intermédiaires, `P3` le sommet retenu. Les flèches indiquent les prérequis de contenu, indépendamment de l'outil d'exécution. Les liens utilisent les chemins relatifs au présent README ; les tables du chantier 2 donnent les chemins relatifs à la racine du dépôt. Les jumeaux anglais `*_en.ipynb` sont exclus, mais les versions Python, C#, Rust et Lean restent des fichiers distincts dans les comptes. Leur présence ensemble à un palier ne signifie pas plusieurs sujets.

### 1. Groupes et actions

**Escalier proposé —** loi de groupe, exemples et sous-groupes (P0) → groupes finis, permutations, actions et classes de conjugaison (P1) → Sylow, structure des groupes abéliens, représentations et cohomologie (P2) → actions géométriques sur arbres et bâtiments, puis groupes sporadiques et problème inverse de Galois (P3).

Le chaînage est : loi et exemples → vocabulaire des actions et des classes → théorèmes de structure et invariants → constructions géométriques et cas sporadiques.

| Palier | Carnets existants |
|---|---|
| P0 — loi de groupe, exemples, sous-groupes | **VIDE** : pas de carnet consacré aux premières définitions, aux ordres d'éléments et aux morphismes élémentaires. |
| P1 — groupes finis et actions | [20-sylow-p-sous-groupes](../SymbolicAI/Lean/Serre100/20-sylow-p-sous-groupes.ipynb), pour sa machine des groupes de permutations ; [19-arbres-ping-pong-sl2](../SymbolicAI/Lean/Serre100/19-arbres-ping-pong-sl2.ipynb), pour l'action de SL₂(ℤ) ; [05-table-de-caracteres](../SymbolicAI/Lean/Serre100/05-table-de-caracteres.ipynb), pour classes de conjugaison et représentations ; [20b-groupes-abeliens-finis](../SymbolicAI/Lean/Serre100/20b-groupes-abeliens-finis.ipynb). |
| P2 — structure, représentations, cohomologie et groupes formels | [20-sylow-p-sous-groupes](../SymbolicAI/Lean/Serre100/20-sylow-p-sous-groupes.ipynb) ; [20b-groupes-abeliens-finis](../SymbolicAI/Lean/Serre100/20b-groupes-abeliens-finis.ipynb) ; [20c-cohomologie-groupe-calculee](../SymbolicAI/Lean/Serre100/20c-cohomologie-groupe-calculee.ipynb) ; [05-table-de-caracteres](../SymbolicAI/Lean/Serre100/05-table-de-caracteres.ipynb) ; [02-monstrous-moonshine-invariant-j](Mathematiques/Langlands/02-monstrous-moonshine-invariant-j.ipynb) ; [GROTH-06-FormalGroups-Lean](../SymbolicAI/Lean/Grothendieck/GROTH-06-FormalGroups-Lean.ipynb). |
| P3 — actions géométriques et groupes sporadiques | [19-arbres-ping-pong-sl2](../SymbolicAI/Lean/Serre100/19-arbres-ping-pong-sl2.ipynb), action sur un arbre et lemme du ping-pong ; [31-squelette-soule-sl3](../SymbolicAI/Lean/Serre100/31-squelette-soule-sl3.ipynb) ; [02-monstrous-moonshine-invariant-j](Mathematiques/Langlands/02-monstrous-moonshine-invariant-j.ipynb) ; [04-umbral-moonshine-reseaux-niemeier](Mathematiques/Langlands/04-umbral-moonshine-reseaux-niemeier.ipynb) ; [GALOIS-03-Probleme-Inverse-M23-Python](Mathematiques/Galois/GALOIS-03-Probleme-Inverse-M23-Python.ipynb) et [compagnon Lean](Mathematiques/Galois/GALOIS-03-Probleme-Inverse-M23-Lean.ipynb). |
| Illustrations dynamiques | [KNOTS-05-Dynamique-Tresses-Python](../SymbolicAI/Lean/Noeuds/KNOTS-05-Dynamique-Tresses-Python.ipynb) et [KNOTS-05-Dynamique-Tresses-CSharp](../SymbolicAI/Lean/Noeuds/KNOTS-05-Dynamique-Tresses-CSharp.ipynb) : mots de tresses et action d'Artin, hors comptage de l'escalier principal. |

### 2. Anneaux et corps

**Escalier proposé —** anneaux, morphismes, idéaux et quotients (P0) → corps, corps finis et calcul dans Z/nZ (P1) → extensions, corps quadratiques, discriminants et relèvements (P2) → théorie de ramification, algèbres de dimension supérieure et arithmétique des courbes (P3).

Le chaînage est : axiomes d'anneau et idéaux → corps et arithmétique modulaire → extensions et invariants → ramification, croissance des algèbres et applications arithmétiques.

| Palier | Carnets existants |
|---|---|
| P0 — anneaux, morphismes, idéaux et quotients | **VIDE** : pas de carnet général consacré à ces définitions ; les idéaux apparaissent surtout comme outils de la géométrie algébrique. |
| P1 — corps finis et calcul modulaire | [01-corps-finis-borne-hasse](../SymbolicAI/Lean/Serre100/01-corps-finis-borne-hasse.ipynb) ; [01b-chevalley-warning-divisibilite-solutions](../SymbolicAI/Lean/Serre100/01b-chevalley-warning-divisibilite-solutions.ipynb) ; [02-valeurs-zeta-multiples-finies](../SymbolicAI/Lean/Serre100/02-valeurs-zeta-multiples-finies.ipynb) ; [ANALYSE-03-PFR-Lean](../SymbolicAI/Lean/Analyse/ANALYSE-03-PFR-Lean.ipynb), pour F₂ⁿ comme cadre de la théorie additive (à vérifier : groupe additif et cosets, pas un cours de corps finis). |
| P2 — extensions et invariants | [11-corps-quadratiques-reciprocite-quadratique](../SymbolicAI/Lean/Serre100/11-corps-quadratiques-reciprocite-quadratique.ipynb) ; [18-discriminant-ramification-critere-dedekind](../SymbolicAI/Lean/Serre100/18-discriminant-ramification-critere-dedekind.ipynb) ; [22-vecteurs-witt-frobenius](../SymbolicAI/Lean/Serre100/22-vecteurs-witt-frobenius.ipynb) ; [08-serre-dans-mathlib-Lean](../SymbolicAI/Lean/Serre100/08-serre-dans-mathlib-Lean.ipynb), comme tour transversal de cinq constructions de Mathlib (à vérifier : la série visée dépend de la station, dont des anneaux de valuation discrète) ; [27-pell-fermat](../SymbolicAI/Lean/Serre100/27-pell-fermat.ipynb). |
| P3 — ramification, croissance des algèbres et courbes | [GROTH-05-MvPowerSeries-Lean](../SymbolicAI/Lean/Grothendieck/GROTH-05-MvPowerSeries-Lean.ipynb), séries formelles multivariées et idéal d'augmentation ; [GROTH-05b-GelfandKirillov-Python](../SymbolicAI/Lean/Grothendieck/GROTH-05b-GelfandKirillov-Python.ipynb) ; [GROTH-07-Capacity-Python](../SymbolicAI/Lean/Grothendieck/GROTH-07-Capacity-Python.ipynb) et [GROTH-07-Capacity-Lean](../SymbolicAI/Lean/Grothendieck/GROTH-07-Capacity-Lean.ipynb) ; [GROTH-08-Stacks-Enonce-Faux-Python](../SymbolicAI/Lean/Grothendieck/GROTH-08-Stacks-Enonce-Faux-Python.ipynb), autour d'un anneau de polynômes et d'un bimodule ; [Riemann–Roch](Mathematiques/Riemann200/11-riemann-roch.ipynb) ; [Szpiro–Pasten](Mathematiques/Langlands/05-szpiro-pasten-2026.ipynb) ; [Chabauty–Kim](Mathematiques/Langlands/07-chabauty-kim-iwasawa-python.ipynb). |

### 3. Théorie de Galois

**Escalier proposé —** polynômes, racines, corps de rupture et automorphismes (P0) → correspondance de Galois, sous-groupes et extensions intermédiaires (P1) → calcul d'un groupe de Galois, factorisation modulo p et Frobenius (P2) → problème inverse de Galois et exemples sporadiques (P3).

Le chaînage est : racines et automorphismes → correspondance avec les sous-groupes → décomposition et calcul du groupe → problème inverse.

| Palier | Carnets existants |
|---|---|
| P0 — polynômes, racines et automorphismes | [GALOIS-01 — Polynômes, racines et automorphismes](Mathematiques/Galois/GALOIS-01-Polynomes-Racines-Automorphismes-Python.ipynb). |
| P1 — correspondance de Galois | [GALOIS-02 — Correspondance de Galois et extensions intermédiaires](Mathematiques/Galois/GALOIS-02-Correspondance-Galois-Extensions-Intermediaires-Python.ipynb). |
| P2 — calcul et décomposition | [25-groupe-galois-calcule](../SymbolicAI/Lean/Serre100/25-groupe-galois-calcule.ipynb) ; [17-chebotarev-frobenius-types-cycles](../SymbolicAI/Lean/Serre100/17-chebotarev-frobenius-types-cycles.ipynb) ; [18-discriminant-ramification-critere-dedekind](../SymbolicAI/Lean/Serre100/18-discriminant-ramification-critere-dedekind.ipynb). Ces trois carnets supposent la correspondance plutôt qu'ils ne l'introduisent. |
| P3 — problème inverse | [GALOIS-03-Probleme-Inverse-M23-Python](Mathematiques/Galois/GALOIS-03-Probleme-Inverse-M23-Python.ipynb) ; [GALOIS-03-Probleme-Inverse-M23-Lean](Mathematiques/Galois/GALOIS-03-Probleme-Inverse-M23-Lean.ipynb). Les deux fichiers forment une même entrée avancée. |

Pour atteindre le problème inverse, commencez par regarder comment un automorphisme permute les racines d’un polynôme. La correspondance de Galois donne ensuite un sens aux sous-groupes rencontrés. Avec les exemples de `Serre100`, on peut passer de la factorisation modulo un nombre premier à des renseignements sur le groupe. La question change enfin de sens avec M₂₃. En partant du groupe souhaité, peut-on retrouver une extension qui le réalise ?

**Repère de lecture pour les anciens liens.** Le problème inverse pour M₂₃, auparavant numéroté `GALOIS-01`, est devenu `GALOIS-03` dans les versions Python et Lean. Les entrées `GALOIS-01` et `GALOIS-02` assurent désormais P0 et P1. P2 réemploie les carnets 17, 18 et 25 de `Serre100`. Le suivi des étapes figure sous #30001 (P0 #30144, P1 #30145, P2 #30146, P3 #30147, synthèse #30148).

### 4. Algèbre linéaire

**Escalier proposé —** espaces vectoriels, sommes directes, familles libres, bases et dimension (P0) → applications linéaires, noyau, image, rang et isomorphismes (P1) → valeurs propres, produits scalaires et opérateurs (P2) → théorème spectral, formes canoniques, trace et déterminant, puis applications formelles (P3).

Le chaînage est : dimension et bases → applications et rang → structure spectrale et produits scalaires → formes canoniques et applications.

| Palier | Carnets existants |
|---|---|
| P0 — espaces vectoriels et dimension | [LINEAR-01-Espaces-Vectoriels-Lean](Mathematiques/AlgebreLineaire/LINEAR-01-Espaces-Vectoriels-Lean.ipynb). Le carnet traite aussi familles libres, bases, dimension et Grassmann. |
| P1 — applications linéaires et rang | [LINEAR-02-Applications-Lineaires-Lean](Mathematiques/AlgebreLineaire/LINEAR-02-Applications-Lineaires-Lean.ipynb). |
| P2 — valeurs propres et produits scalaires | **VIDE** : les carnets prévus sur les polynômes, valeurs propres et produits scalaires ne sont pas écrits. Le permanent apparaît dans [ANALYSE-12-Comptage-Matching-Lean-Python](../SymbolicAI/Lean/Analyse/ANALYSE-12-Comptage-Matching-Lean-Python.ipynb), mais ce carnet n'enseigne pas la suite du programme d'algèbre linéaire : il reste une illustration (à vérifier), non comptée comme marche P2. |
| P3 — formes canoniques et applications | **VIDE dans LINEAR** pour le théorème spectral, les formes canoniques, la trace et le déterminant. Le capstone [Lean-11c-Escalier-Algebre-Lineaire](../SymbolicAI/Lean/Lean-11c-Escalier-Algebre-Lineaire.ipynb) vérifie le socle et mesure la surface restante ; [Lean-12-Sensitivity-Theorem](../SymbolicAI/Lean/Lean-12-Sensitivity-Theorem.ipynb) et [Lean-13-Kochen-Specker](../SymbolicAI/Lean/Lean-13-Kochen-Specker.ipynb) sont des applications, non les marches manquantes. |

**Lecture franche :** il y a bien un début d'escalier avec `LINEAR-01` puis `LINEAR-02`, mais il s'arrête après le théorème du rang. Le manque décisif pour les applications amont est le produit scalaire sur ℂ ; les sept carnets restants du programme annoncé sont absents. Les capstones de sensibilité et de Kochen–Specker n'ont donc pas encore leur accès linéaire complet.

### 5. Théorie des nombres (élémentaire, algébrique, analytique)

Les trois branches partagent les notions de divisibilité, de congruences et de caractères, puis divergent. Les carnets `Serre100`, `Riemann200` et `Langlands` sont des illustrations et des sommets de ces théories, non une rampe complète depuis les définitions.

**Élémentaire —** divisibilité, pgcd, Euclide et primalité (P0) → congruences, inversibles, indicatrice d'Euler et inversion de Möbius (P1) → résidus, équations diophantiennes et partitions (P2) → lois de réciprocité et principes locaux-globaux (P3).

Le chaînage est : division et primalité → calcul modulaire et fonctions arithmétiques → équations et partitions → réciprocité et local-global.

| Palier | Carnets existants |
|---|---|
| P0 — Euclide et primalité | [NOMBRES-01-Divisibilite-Pgcd-Euclide-Primalite-Python](Mathematiques/Nombres/NOMBRES-01-Divisibilite-Pgcd-Euclide-Primalite-Python.ipynb) et [Rust](Mathematiques/Nombres/NOMBRES-01-Divisibilite-Pgcd-Euclide-Primalite-Rust.ipynb). Division euclidienne, algorithme d'Euclide et Bézout, crible et primalité par trois voies, décomposition en facteurs premiers. |
| P1 — congruences et fonctions arithmétiques | [28-inversion-mobius-phi-euler](../SymbolicAI/Lean/Serre100/28-inversion-mobius-phi-euler.ipynb) ; [01b-chevalley-warning-divisibilite-solutions](../SymbolicAI/Lean/Serre100/01b-chevalley-warning-divisibilite-solutions.ipynb). |
| P2 — résidus, équations et partitions | [11-corps-quadratiques-reciprocite-quadratique](../SymbolicAI/Lean/Serre100/11-corps-quadratiques-reciprocite-quadratique.ipynb) ; [13-jacobi-kronecker-reciprocite-II](../SymbolicAI/Lean/Serre100/13-jacobi-kronecker-reciprocite-II.ipynb) ; [15-quatre-carres-lagrange](../SymbolicAI/Lean/Serre100/15-quatre-carres-lagrange.ipynb) ; [26-trois-carres-legendre](../SymbolicAI/Lean/Serre100/26-trois-carres-legendre.ipynb) ; [27-pell-fermat](../SymbolicAI/Lean/Serre100/27-pell-fermat.ipynb) ; [29-reciprocite-quadratique-legendre](../SymbolicAI/Lean/Serre100/29-reciprocite-quadratique-legendre.ipynb) ; [30-fonction-partition-nombres-pentagonaux](../SymbolicAI/Lean/Serre100/30-fonction-partition-nombres-pentagonaux.ipynb) ; [NOMBRES-02-Approximation-Diophantienne-Liouville-Roth-Ridout-Python](Mathematiques/Nombres/NOMBRES-02-Approximation-Diophantienne-Liouville-Roth-Ridout-Python.ipynb). Approximation diophantienne : exposant de qualité, fractions continues, inégalité de Liouville démontrée, constante de Liouville exacte, normes p-adiques, énoncés explicites de Roth et Ridout cités et évalués (statut daté). |
| P3 — réciprocité et local-global | [14-formes-quadratiques-composition-gauss](../SymbolicAI/Lean/Serre100/14-formes-quadratiques-composition-gauss.ipynb) ; [24-hasse-minkowski-principe-local-global](../SymbolicAI/Lean/Serre100/24-hasse-minkowski-principe-local-global.ipynb). |

**Algébrique —** corps quadratiques et entiers algébriques (P0) → formes quadratiques, nombre de classes et unités (P1) → décomposition des premiers, ramification et Frobenius (P2) → géométrie arithmétique, hauteurs et méthodes non commutatives (P3).

Le chaînage est : entiers algébriques et normes → classes et unités → ramification et Frobenius → hauteurs et géométrie arithmétique.

| Palier | Carnets existants |
|---|---|
| P0 — entiers algébriques | [11-corps-quadratiques-reciprocite-quadratique](../SymbolicAI/Lean/Serre100/11-corps-quadratiques-reciprocite-quadratique.ipynb) ; **manque** une introduction générale aux entiers algébriques, anneaux d'entiers et normes. |
| P1 — classes et unités | [12-formes-quadratiques-binaires-nombre-classes](../SymbolicAI/Lean/Serre100/12-formes-quadratiques-binaires-nombre-classes.ipynb) ; [14-formes-quadratiques-composition-gauss](../SymbolicAI/Lean/Serre100/14-formes-quadratiques-composition-gauss.ipynb) ; [27-pell-fermat](../SymbolicAI/Lean/Serre100/27-pell-fermat.ipynb). |
| P2 — décomposition et ramification | [17-chebotarev-frobenius-types-cycles](../SymbolicAI/Lean/Serre100/17-chebotarev-frobenius-types-cycles.ipynb) ; [18-discriminant-ramification-critere-dedekind](../SymbolicAI/Lean/Serre100/18-discriminant-ramification-critere-dedekind.ipynb) ; [25-groupe-galois-calcule](../SymbolicAI/Lean/Serre100/25-groupe-galois-calcule.ipynb) ; [22-vecteurs-witt-frobenius](../SymbolicAI/Lean/Serre100/22-vecteurs-witt-frobenius.ipynb). |
| P3 — géométrie arithmétique | [01-corps-finis-borne-hasse](../SymbolicAI/Lean/Serre100/01-corps-finis-borne-hasse.ipynb) ; [05-szpiro-pasten-2026](Mathematiques/Langlands/05-szpiro-pasten-2026.ipynb) ; [07-chabauty-kim-iwasawa-python](Mathematiques/Langlands/07-chabauty-kim-iwasawa-python.ipynb). |

**Analytique —** séries et produits eulériens (P0) → zêta, fonctions L, caractères et premiers en progression (P1) → formule explicite, zéros et statistiques (P2) → formes modulaires, opérateurs de Hecke, modularité et hypothèses de Riemann généralisées (P3).

Le chaînage est : séries et produits → zêta et fonctions L → formule explicite et zéros → formes modulaires et modularité.

| Palier | Carnets existants |
|---|---|
| P0 — séries et produits | [01-zeta-1859](Mathematiques/Riemann200/01-zeta-1859.ipynb) ; [03-series-rearrangement](Mathematiques/Riemann200/03-series-rearrangement.ipynb) ; [13-bernoulli-zeta-negatifs-todd](Mathematiques/Riemann200/13-bernoulli-zeta-negatifs-todd.ipynb). Une introduction autonome à la convergence et à la théorie analytique des nombres reste à écrire. |
| P1 — zêta et fonctions L | [16-fonctions-l-dirichlet-progression-premiers](../SymbolicAI/Lean/Serre100/16-fonctions-l-dirichlet-progression-premiers.ipynb) ; [02-valeurs-zeta-multiples-finies](../SymbolicAI/Lean/Serre100/02-valeurs-zeta-multiples-finies.ipynb) ; [01-zeta-1859](Mathematiques/Riemann200/01-zeta-1859.ipynb). |
| P2 — formule explicite et zéros | [02-formule-explicite](Mathematiques/Riemann200/02-formule-explicite.ipynb) ; [07-zeros-fonctions-l-gaps-gue](../SymbolicAI/Lean/Serre100/07-zeros-fonctions-l-gaps-gue.ipynb) ; [12-zeros-simples-ligne-critique](Mathematiques/Riemann200/12-zeros-simples-ligne-critique.ipynb) ; [12b-grh-ce-quon-peut-calculer](Mathematiques/Riemann200/12b-grh-ce-quon-peut-calculer.ipynb). |
| P3 — formes modulaires et sommets | [09-congruences-tau-lacunarite-delta](../SymbolicAI/Lean/Serre100/09-congruences-tau-lacunarite-delta.ipynb) ; [21-operateurs-hecke-formes-modulaires](../SymbolicAI/Lean/Serre100/21-operateurs-hecke-formes-modulaires.ipynb) ; [01-formes-modulaires-sl2z-hecke](Mathematiques/Langlands/01-formes-modulaires-sl2z-hecke.ipynb) ; [03-chaine-de-modularite-vers-fermat](Mathematiques/Langlands/03-chaine-de-modularite-vers-fermat.ipynb) ; [06-operateurs-de-hecke-natif](Mathematiques/Langlands/06-operateurs-de-hecke-natif.ipynb) ; [14-deux-annonces-grh-meme-jour](Mathematiques/Riemann200/14-deux-annonces-grh-meme-jour.ipynb). |

**Illustrations à la croisée des branches :** [06-bulles-minkowski](../SymbolicAI/Lean/Serre100/06-bulles-minkowski.ipynb), [10-empilements-borne-lp-cohn-elkies](../SymbolicAI/Lean/Serre100/10-empilements-borne-lp-cohn-elkies.ipynb), [23-e8-viazovska](../SymbolicAI/Lean/Serre100/23-e8-viazovska.ipynb), [02-monstrous-moonshine-invariant-j](Mathematiques/Langlands/02-monstrous-moonshine-invariant-j.ipynb) et [04-umbral-moonshine-reseaux-niemeier](Mathematiques/Langlands/04-umbral-moonshine-reseaux-niemeier.ipynb) relient réseaux, formes modulaires et arithmétique ; ils ne constituent pas une branche séparée de l'escalier.

### 6. Analyse

**Escalier proposé —** réels, suites, limites et convergence (P0) → intégration, séries et Fourier (P1) → analyse complexe, espaces fonctionnels, probabilités et équations aux dérivées partielles (P2) → résultats de recherche et formalisations approfondies (P3).

Le chaînage est : fondements des limites → intégrales et représentations de Fourier → structures analytiques et EDP → résultats avancés et leurs chaînes de preuve.

| Palier | Carnets existants |
|---|---|
| P0 — fondements | [ANALYSE-02-Tao-Lean-Python](../SymbolicAI/Lean/Analyse/ANALYSE-02-Tao-Lean-Python.ipynb), avec complétude, suites de Cauchy et théorème des valeurs intermédiaires ; [03-series-rearrangement](Mathematiques/Riemann200/03-series-rearrangement.ipynb). **Manque** un parcours dédié et progressif limites–continuité–dérivation avant les résultats de recherche. |
| P1 — intégration et Fourier | [04-integrale-riemann](Mathematiques/Riemann200/04-integrale-riemann.ipynb) ; [09-riemann-lebesgue-fourier](Mathematiques/Riemann200/09-riemann-lebesgue-fourier.ipynb) ; [02b-entropie Python](../SymbolicAI/Lean/Analyse/ANALYSE-02b-Entropie-Shannon-Python.ipynb), [C#](../SymbolicAI/Lean/Analyse/ANALYSE-02b-Entropie-Shannon-CSharp.ipynb), [Rust](../SymbolicAI/Lean/Analyse/ANALYSE-02b-Entropie-Shannon-Rust.ipynb), comme entrée vers l'analyse entropique de PFR. |
| P2 — analyse complexe, probabilités et EDP | [ANALYSE-01-Sendov-Lean-Python](../SymbolicAI/Lean/Analyse/ANALYSE-01-Sendov-Lean-Python.ipynb) ; [05-sphere-mobius](Mathematiques/Riemann200/05-sphere-mobius.ipynb) ; [06-surface-riemann](Mathematiques/Riemann200/06-surface-riemann.ipynb) ; [08-riemann-mapping](Mathematiques/Riemann200/08-riemann-mapping.ipynb) ; [10-ondes-riemann](Mathematiques/Riemann200/10-ondes-riemann.ipynb) ; [ANALYSE-03-PFR-Lean](../SymbolicAI/Lean/Analyse/ANALYSE-03-PFR-Lean.ipynb) et primitives [Python](../SymbolicAI/Lean/Analyse/ANALYSE-04-PFR-Primitives-Python.ipynb), [C#](../SymbolicAI/Lean/Analyse/ANALYSE-04-PFR-Primitives-CSharp.ipynb), [Rust](../SymbolicAI/Lean/Analyse/ANALYSE-04-PFR-Primitives-Rust.ipynb) ; [ANALYSE-07-Percolation-Critique](../SymbolicAI/Lean/Analyse/ANALYSE-07-Percolation-Critique.ipynb) ; [ANALYSE-13-Smoothing-Local-Kakeya](../SymbolicAI/Lean/Analyse/ANALYSE-13-Smoothing-Local-Kakeya.ipynb). |
| P3 — recherche et sommets | [ANALYSE-05-KLS-Lean-Python](../SymbolicAI/Lean/Analyse/ANALYSE-05-KLS-Lean-Python.ipynb) ; [ANALYSE-05b-KLS-Song-Zhang-O1](../SymbolicAI/Lean/Analyse/ANALYSE-05b-KLS-Song-Zhang-O1.ipynb) ; [ANALYSE-06-Sensibilite-2026-Lean-Python](../SymbolicAI/Lean/Analyse/ANALYSE-06-Sensibilite-2026-Lean-Python.ipynb) et [ANALYSE-06b-Sensibilite-2026-Lean](../SymbolicAI/Lean/Analyse/ANALYSE-06b-Sensibilite-2026-Lean.ipynb) ; [ANALYSE-12-Comptage-Matching-Lean-Python](../SymbolicAI/Lean/Analyse/ANALYSE-12-Comptage-Matching-Lean-Python.ipynb) ; [ANALYSE-14-Euler-Navier-Stokes-Python](../SymbolicAI/Lean/Analyse/ANALYSE-14-Euler-Navier-Stokes-Python.ipynb) ; [12-zeros-simples-ligne-critique](Mathematiques/Riemann200/12-zeros-simples-ligne-critique.ipynb). |
| Approfondissements ANALYSE-14 | [ANALYSE-14b-Lire-Ecoulement-Python](../SymbolicAI/Lean/Analyse/ANALYSE-14b-Lire-Ecoulement-Python.ipynb), champ modèle et lois d'échelle ; [ANALYSE-14c-Certificats-Chaine-Euler-Python](../SymbolicAI/Lean/Analyse/ANALYSE-14c-Certificats-Chaine-Euler-Python.ipynb), certificats et critère BKM ; [ANALYSE-14d-Chronologie-Navier-Stokes-Python](../SymbolicAI/Lean/Analyse/ANALYSE-14d-Chronologie-Navier-Stokes-Python.ipynb), réception et portée des annonces. Ces trois carnets approfondissent le sommet, sans ajouter la rampe élémentaire manquante. |
| Carnets périphériques | [ANALYSE-08-Ramsey-VdW](../SymbolicAI/Lean/Analyse/ANALYSE-08-Ramsey-VdW.ipynb), [C#](../SymbolicAI/Lean/Analyse/ANALYSE-08-Ramsey-VdW-CSharp.ipynb), [Rust](../SymbolicAI/Lean/Analyse/ANALYSE-08-Ramsey-VdW-Rust.ipynb) : combinatoire et méthode probabiliste ; [ANALYSE-09-Tuilage-Aperiodique](../SymbolicAI/Lean/Analyse/ANALYSE-09-Tuilage-Aperiodique.ipynb) et [C#](../SymbolicAI/Lean/Analyse/ANALYSE-09-Tuilage-Aperiodique-CSharp.ipynb) : pavages discrets ; [ANALYSE-10-Reflexion-Thurston-Python](../SymbolicAI/Lean/Analyse/ANALYSE-10-Reflexion-Thurston-Python.ipynb) et [ANALYSE-11-Synthese-Transverse-Digestions-Python](../SymbolicAI/Lean/Analyse/ANALYSE-11-Synthese-Transverse-Digestions-Python.ipynb) : méthodologie des preuves et synthèse. Ils restent dans l'inventaire, sans être présentés comme des marches d'analyse classique. |

Le [capstone Lean-20](../SymbolicAI/Lean/Lean-20-Capstone-Digestions-Tao-Python.ipynb) est un escalier vers la sous-série `ANALYSE` et ses méthodes de digestion, pas un substitut aux premières notions d'analyse.

### 7. Géométrie

**Escalier proposé —** figure, coordonnées et équations (P0) → preuve algébrique par idéaux, Gröbner et élimination (P1) → méthodes de Wu, Ritt, DD+AR et formalisation (P2) → géométrie riemannienne, hyperbolique, conforme et feuilletages (P3).

Le chaînage est : modéliser une figure → certifier par l'algèbre → comparer les moteurs de preuve → passer aux géométries métriques et aux variétés.

| Palier | Carnets existants |
|---|---|
| P0 — de la figure à l'équation | [Geometry-01-From-Figure-To-Equation-Python](Mathematiques/Geometry/Geometry-01-From-Figure-To-Equation-Python.ipynb) ; [Lean-38-Capstone-Geometry-Lean-Python](Mathematiques/Geometry/Lean-38-Capstone-Geometry-Lean-Python.ipynb), comme escalier vers les garanties successives. |
| P1 — preuve algébrique | [Geometry-02-From-Equation-To-Proof-Python](Mathematiques/Geometry/Geometry-02-From-Equation-To-Proof-Python.ipynb) ; [Geometry-02b-Saturation-Nullstellensatz-Python](Mathematiques/Geometry/Geometry-02b-Saturation-Nullstellensatz-Python.ipynb) ; [Geometry-03-Wu-Method-Python](Mathematiques/Geometry/Geometry-03-Wu-Method-Python.ipynb). |
| P2 — moteurs et formalisation | [Geometry-03b-Ritt-Decomposition-Python](Mathematiques/Geometry/Geometry-03b-Ritt-Decomposition-Python.ipynb) ; [Geometry-04-DD-AR-Python](Mathematiques/Geometry/Geometry-04-DD-AR-Python.ipynb) et [C#](Mathematiques/Geometry/Geometry-04-DD-AR-CSharp.ipynb) ; [Geometry-04b-IMO-AG-30-Python](Mathematiques/Geometry/Geometry-04b-IMO-AG-30-Python.ipynb) ; [Geometry-05-Pont-Formel-Python](Mathematiques/Geometry/Geometry-05-Pont-Formel-Python.ipynb). |
| P3 — métriques, variétés et géométrie hyperbolique | [07-geometrie-riemannienne](Mathematiques/Riemann200/07-geometrie-riemannienne.ipynb) ; [15-espace-tangent-par-les-courbes](Mathematiques/Riemann200/15-espace-tangent-par-les-courbes.ipynb) ; [05-sphere-mobius](Mathematiques/Riemann200/05-sphere-mobius.ipynb) ; [08-riemann-mapping](Mathematiques/Riemann200/08-riemann-mapping.ipynb) ; [KNOTS-04-Geometrie-Hyperbolique-Python](../SymbolicAI/Lean/Noeuds/KNOTS-04-Geometrie-Hyperbolique-Python.ipynb) ; [KNOTS-06-Empilements-Cercles-Python](../SymbolicAI/Lean/Noeuds/KNOTS-06-Empilements-Cercles-Python.ipynb) et [C#](../SymbolicAI/Lean/Noeuds/KNOTS-06-Empilements-Cercles-CSharp.ipynb) ; [KNOTS-07-Feuilletages-Godbillon-Vey-Python](../SymbolicAI/Lean/Noeuds/KNOTS-07-Feuilletages-Godbillon-Vey-Python.ipynb). |

**Paliers intermédiaires encore vides :** une introduction autonome aux variétés différentielles et cartes, avant l'espace tangent et la courbure ; une montée dédiée à la géométrie hyperbolique avant les complémentaires de nœuds et Mostow. Les carnets cités à P3 sont des portes avancées, non un cours général de géométrie différentielle.

### 8. Topologie et catégories (Grothendieck)

**Escalier proposé —** espaces topologiques, continuité et exemples finis (P0) → catégories, foncteurs, transformations naturelles et Yoneda (P1) → sites, faisceaux, cohomologie et schémas (P2) → champs, lecture critique du Stacks Project et théorèmes globaux (Riemann–Roch) (P3).

Le chaînage est : notions topologiques → langage catégorique → faisceaux et cohomologie → constructions avancées et théorèmes qui les mobilisent.

| Palier | Carnets existants |
|---|---|
| P0 — première topologie | **VIDE** : pas de carnet général sur espaces topologiques, voisinages, continuité et compacité. [03-cohomologie-cech-espaces-finis](../SymbolicAI/Lean/Serre100/03-cohomologie-cech-espaces-finis.ipynb) introduit les espaces d'Alexandrov dans son cadre particulier (illustration, non comptée) ; il ne remplace pas cette marche générale. |
| P1 — catégories, foncteurs et Yoneda | [GROTH-01-Categories-Mathlib-Lean](../SymbolicAI/Lean/Grothendieck/GROTH-01-Categories-Mathlib-Lean.ipynb), explicitement la « marche manquante » pour catégories, foncteurs et adjonctions ; [04-lemme-yoneda-categories-finies](../SymbolicAI/Lean/Serre100/04-lemme-yoneda-categories-finies.ipynb). |
| P2 — sites, faisceaux et cohomologie | [GROTH-03-Atelier-Python](../SymbolicAI/Lean/Grothendieck/GROTH-03-Atelier-Python.ipynb) ; [GROTH-04-Companion-Lean](../SymbolicAI/Lean/Grothendieck/GROTH-04-Companion-Lean.ipynb) ; [03-cohomologie-cech-espaces-finis](../SymbolicAI/Lean/Serre100/03-cohomologie-cech-espaces-finis.ipynb). |
| P3 — champs, Stacks Project et théorèmes globaux | [GROTH-08-Stacks-Enonce-Faux-Python](../SymbolicAI/Lean/Grothendieck/GROTH-08-Stacks-Enonce-Faux-Python.ipynb) ; [11-riemann-roch](Mathematiques/Riemann200/11-riemann-roch.ipynb). |
| Hors escalier de la théorie | [GROTH-02-Tribut-Python](../SymbolicAI/Lean/Grothendieck/GROTH-02-Tribut-Python.ipynb) est un hommage biographique et lexique du langage grothendieckien dans Mathlib, non un cours de catégories. [GROTH-05-MvPowerSeries-Lean](../SymbolicAI/Lean/Grothendieck/GROTH-05-MvPowerSeries-Lean.ipynb), [GROTH-05b-GelfandKirillov-Python](../SymbolicAI/Lean/Grothendieck/GROTH-05b-GelfandKirillov-Python.ipynb) et [GROTH-07-Capacity-Python](../SymbolicAI/Lean/Grothendieck/GROTH-07-Capacity-Python.ipynb) relèvent de l'algèbre commutative (séries formelles, croissance des algèbres) : ils sont placés en anneaux et corps. [GROTH-06-FormalGroups-Lean](../SymbolicAI/Lean/Grothendieck/GROTH-06-FormalGroups-Lean.ipynb) est placé en groupes et actions. |

Les sept fichiers retenus dans la carte ci-dessous laissent ouverte l’introduction à la topologie générale. Le dossier Grothendieck a progressé au-delà de cette sélection. [Les sites](../SymbolicAI/Lean/Grothendieck/GROTH-09-Sites-Topologies-Python.ipynb) introduisent cribles et axiomes sur un exemple fini. [Les faisceaux](../SymbolicAI/Lean/Grothendieck/GROTH-10-SheavesOnSpaces-Python.ipynb) permettent de poursuivre jusqu’aux tiges. Les séries formelles, la croissance des algèbres et les groupes formels du même dossier relèvent d’autres parcours.

### 9. Nœuds

**Escalier proposé —** diagrammes, isotopie et mouvements de Reidemeister (P0) → coloriages, polynômes et autres invariants (P1) → structure formelle, tresses et géométrie du complémentaire (P2) → hyperbolicité, chirurgie de Dehn, Mostow, empilements conformes et feuilletages (P3).

Le chaînage est : représenter un nœud → le distinguer par invariants → relier diagrammes, groupes et géométrie → résultats structurels de dimension 3.

| Palier | Carnets existants |
|---|---|
| P0 — diagrammes et Reidemeister | [KNOTS-01-Conway-Proofs-Lean-Python](../SymbolicAI/Lean/Noeuds/KNOTS-01-Conway-Proofs-Lean-Python.ipynb), avec définitions et visualisations ; [KNOTS-03-Companion-Formel-Lean-Python](../SymbolicAI/Lean/Noeuds/KNOTS-03-Companion-Formel-Lean-Python.ipynb), pour les structures et mouvements formalisés. Une première marche progressive diagramme–isotopie, indépendante du récit Conway–Piccirillo, reste à dégager. |
| P1 — invariants | [KNOTS-02-Invariants-Python](../SymbolicAI/Lean/Noeuds/KNOTS-02-Invariants-Python.ipynb) ; [KNOTS-01-Conway-Proofs-Lean-Python](../SymbolicAI/Lean/Noeuds/KNOTS-01-Conway-Proofs-Lean-Python.ipynb), pour tricolorité de Fox, polynôme d'Alexander, mutation et sliceness. |
| P2 — formel, tresses et complémentaire | [KNOTS-03-Companion-Formel-Lean-Python](../SymbolicAI/Lean/Noeuds/KNOTS-03-Companion-Formel-Lean-Python.ipynb) ; [KNOTS-05-Dynamique-Tresses-Python](../SymbolicAI/Lean/Noeuds/KNOTS-05-Dynamique-Tresses-Python.ipynb) et [C#](../SymbolicAI/Lean/Noeuds/KNOTS-05-Dynamique-Tresses-CSharp.ipynb). |
| P3 — dimension 3 et sommets | [KNOTS-04-Geometrie-Hyperbolique-Python](../SymbolicAI/Lean/Noeuds/KNOTS-04-Geometrie-Hyperbolique-Python.ipynb) ; [KNOTS-06-Empilements-Cercles-Python](../SymbolicAI/Lean/Noeuds/KNOTS-06-Empilements-Cercles-Python.ipynb) et [C#](../SymbolicAI/Lean/Noeuds/KNOTS-06-Empilements-Cercles-CSharp.ipynb) ; [KNOTS-07-Feuilletages-Godbillon-Vey-Python](../SymbolicAI/Lean/Noeuds/KNOTS-07-Feuilletages-Godbillon-Vey-Python.ipynb). |

**Palier transversal vide :** le groupe fondamental et le groupe de nœud ne disposent pas d'un carnet introductif dédié ; le passage diagramme → groupe → géométrie du complémentaire reste à construire explicitement.

## Chantier 2 — mesure falsifiable

### Convention de comptage

Les comptes de sous-séries mesurent **tous** les fichiers `.ipynb` sous `origin/main`, après exclusion des seuls suffixes `_en.ipynb`. Les comptes par palier reprennent les placements détaillés ci-dessus, y compris les réemplois d'un même carnet dans plusieurs théories ou paliers lorsqu'il couvre réellement ces sujets. Un total par théorie compte une fois chaque chemin placé dans son escalier ; les illustrations explicitement hors escalier ne sont pas ajoutées. Les paliers vides valent zéro. Ces deux conventions évitent de présenter les réemplois comme des carnets nouveaux ou les variantes de noyau comme des notions nouvelles.

Révision mesurée : `origin/main` = `1cdc867124f34994a48d40dfa80a7c7736e9a771`. Les introductions des carnets ont été lues à la révision précédente `05bd1588163337f1871df972bac1251584347654` ; entre les deux, seuls `ANALYSE-13` et `ANALYSE-14` ont été modifiés et `ANALYSE-14b/c/d` ajoutés. Ces trois carnets et le README de la sous-série `Analyse` ont été lus à la révision courante, et tous les chemins cités y sont revalidés. Depuis, `NOMBRES-01-Divisibilite-Pgcd-Euclide-Primalite-Python`, puis son jumeau `NOMBRES-01-Divisibilite-Pgcd-Euclide-Primalite-Rust`, ont été ajoutés au palier P0 de la branche élémentaire (section 5) : les comptes de cette branche et les deux lignes de synthèse qui la reprennent sont remesurés avec eux. Le 20 décembre 2026, à la fusion de `464955772f2`, `NOMBRES-02-Approximation-Diophantienne-Liouville-Roth-Ridout-Python` a été ajouté au palier P2 de la même branche : le compte P2 de la table ci-dessous passe de 7 à 8 chemins, celui de la branche élémentaire de 13 à 14, et le total dédoublonné des trois branches de 36 à 37 — remesurés sous la convention de comptage ci-dessus, chaque chemin compté une fois par théorie.

### Comptes par théorie et par palier

`Nb` est le nombre de fichiers placés ; les chemins sont relatifs à la racine du dépôt. La ligne « Analyse — approfondissements ANALYSE-14 » détaille le sous-ensemble P3bis inclus dans le total des fichiers placés en analyse ; elle ne s'y additionne pas une seconde fois. Les théories à trois branches ont une ligne par branche, puis un total de chemins distincts.

| Théorie / branche | Palier | Nb | Chemin(s) |
|---|---|---:|---|
| Groupes et actions | P0 | 0 | VIDE |
|  | P1 | 4 | `MyIA.AI.Notebooks/SymbolicAI/Lean/Serre100/19-arbres-ping-pong-sl2.ipynb` ; `MyIA.AI.Notebooks/SymbolicAI/Lean/Serre100/20-sylow-p-sous-groupes.ipynb` ; `MyIA.AI.Notebooks/SymbolicAI/Lean/Serre100/20b-groupes-abeliens-finis.ipynb` ; `MyIA.AI.Notebooks/SymbolicAI/Lean/Serre100/05-table-de-caracteres.ipynb` |
|  | P2 | 6 | `MyIA.AI.Notebooks/SymbolicAI/Lean/Serre100/20-sylow-p-sous-groupes.ipynb` ; `MyIA.AI.Notebooks/SymbolicAI/Lean/Serre100/20b-groupes-abeliens-finis.ipynb` ; `MyIA.AI.Notebooks/SymbolicAI/Lean/Serre100/20c-cohomologie-groupe-calculee.ipynb` ; `MyIA.AI.Notebooks/SymbolicAI/Lean/Serre100/05-table-de-caracteres.ipynb` ; `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Langlands/02-monstrous-moonshine-invariant-j.ipynb` ; `MyIA.AI.Notebooks/SymbolicAI/Lean/Grothendieck/GROTH-06-FormalGroups-Lean.ipynb` |
|  | P3 | 6 | `MyIA.AI.Notebooks/SymbolicAI/Lean/Serre100/19-arbres-ping-pong-sl2.ipynb` ; `MyIA.AI.Notebooks/SymbolicAI/Lean/Serre100/31-squelette-soule-sl3.ipynb` ; `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Langlands/02-monstrous-moonshine-invariant-j.ipynb` ; `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Langlands/04-umbral-moonshine-reseaux-niemeier.ipynb` ; `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Galois/GALOIS-03-Probleme-Inverse-M23-Python.ipynb` ; `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Galois/GALOIS-03-Probleme-Inverse-M23-Lean.ipynb` |
| Anneaux et corps | P0 | 0 | VIDE |
|  | P1 | 4 | `MyIA.AI.Notebooks/SymbolicAI/Lean/Serre100/01-corps-finis-borne-hasse.ipynb` ; `MyIA.AI.Notebooks/SymbolicAI/Lean/Serre100/01b-chevalley-warning-divisibilite-solutions.ipynb` ; `MyIA.AI.Notebooks/SymbolicAI/Lean/Serre100/02-valeurs-zeta-multiples-finies.ipynb` ; `MyIA.AI.Notebooks/SymbolicAI/Lean/Analyse/ANALYSE-03-PFR-Lean.ipynb` |
|  | P2 | 5 | `MyIA.AI.Notebooks/SymbolicAI/Lean/Serre100/11-corps-quadratiques-reciprocite-quadratique.ipynb` ; `MyIA.AI.Notebooks/SymbolicAI/Lean/Serre100/18-discriminant-ramification-critere-dedekind.ipynb` ; `MyIA.AI.Notebooks/SymbolicAI/Lean/Serre100/22-vecteurs-witt-frobenius.ipynb` ; `MyIA.AI.Notebooks/SymbolicAI/Lean/Serre100/08-serre-dans-mathlib-Lean.ipynb` ; `MyIA.AI.Notebooks/SymbolicAI/Lean/Serre100/27-pell-fermat.ipynb` |
|  | P3 | 8 | `MyIA.AI.Notebooks/SymbolicAI/Lean/Grothendieck/GROTH-05-MvPowerSeries-Lean.ipynb` ; `MyIA.AI.Notebooks/SymbolicAI/Lean/Grothendieck/GROTH-05b-GelfandKirillov-Python.ipynb` ; `MyIA.AI.Notebooks/SymbolicAI/Lean/Grothendieck/GROTH-07-Capacity-Python.ipynb` ; `MyIA.AI.Notebooks/SymbolicAI/Lean/Grothendieck/GROTH-07-Capacity-Lean.ipynb` ; `MyIA.AI.Notebooks/SymbolicAI/Lean/Grothendieck/GROTH-08-Stacks-Enonce-Faux-Python.ipynb` ; `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Riemann200/11-riemann-roch.ipynb` ; `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Langlands/05-szpiro-pasten-2026.ipynb` ; `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Langlands/07-chabauty-kim-iwasawa-python.ipynb` |
| Théorie de Galois | P0 | 1 | `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Galois/GALOIS-01-Polynomes-Racines-Automorphismes-Python.ipynb` |
|  | P1 | 1 | `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Galois/GALOIS-02-Correspondance-Galois-Extensions-Intermediaires-Python.ipynb` |
|  | P2 | 3 | `MyIA.AI.Notebooks/SymbolicAI/Lean/Serre100/25-groupe-galois-calcule.ipynb` ; `MyIA.AI.Notebooks/SymbolicAI/Lean/Serre100/17-chebotarev-frobenius-types-cycles.ipynb` ; `MyIA.AI.Notebooks/SymbolicAI/Lean/Serre100/18-discriminant-ramification-critere-dedekind.ipynb` |
|  | P3 | 2 | `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Galois/GALOIS-03-Probleme-Inverse-M23-Python.ipynb` ; `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Galois/GALOIS-03-Probleme-Inverse-M23-Lean.ipynb` |
| Algèbre linéaire | P0 | 1 | `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/AlgebreLineaire/LINEAR-01-Espaces-Vectoriels-Lean.ipynb` |
|  | P1 | 1 | `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/AlgebreLineaire/LINEAR-02-Applications-Lineaires-Lean.ipynb` |
|  | P2 | 0 | VIDE |
|  | P3 | 3 | `MyIA.AI.Notebooks/SymbolicAI/Lean/Lean-11c-Escalier-Algebre-Lineaire.ipynb` ; `MyIA.AI.Notebooks/SymbolicAI/Lean/Lean-12-Sensitivity-Theorem.ipynb` ; `MyIA.AI.Notebooks/SymbolicAI/Lean/Lean-13-Kochen-Specker.ipynb` — applications seulement, formes canoniques et produit scalaire toujours absents |
| Nombres — élémentaire | P0 | 2 | `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Nombres/NOMBRES-01-Divisibilite-Pgcd-Euclide-Primalite-Python.ipynb` ; `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Nombres/NOMBRES-01-Divisibilite-Pgcd-Euclide-Primalite-Rust.ipynb` |
|  | P1 | 2 | `MyIA.AI.Notebooks/SymbolicAI/Lean/Serre100/28-inversion-mobius-phi-euler.ipynb` ; `MyIA.AI.Notebooks/SymbolicAI/Lean/Serre100/01b-chevalley-warning-divisibilite-solutions.ipynb` |
|  | P2 | 8 | `MyIA.AI.Notebooks/SymbolicAI/Lean/Serre100/11-corps-quadratiques-reciprocite-quadratique.ipynb` ; `MyIA.AI.Notebooks/SymbolicAI/Lean/Serre100/13-jacobi-kronecker-reciprocite-II.ipynb` ; `MyIA.AI.Notebooks/SymbolicAI/Lean/Serre100/15-quatre-carres-lagrange.ipynb` ; `MyIA.AI.Notebooks/SymbolicAI/Lean/Serre100/26-trois-carres-legendre.ipynb` ; `MyIA.AI.Notebooks/SymbolicAI/Lean/Serre100/27-pell-fermat.ipynb` ; `MyIA.AI.Notebooks/SymbolicAI/Lean/Serre100/29-reciprocite-quadratique-legendre.ipynb` ; `MyIA.AI.Notebooks/SymbolicAI/Lean/Serre100/30-fonction-partition-nombres-pentagonaux.ipynb` ; `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Nombres/NOMBRES-02-Approximation-Diophantienne-Liouville-Roth-Ridout-Python.ipynb` |
|  | P3 | 2 | `MyIA.AI.Notebooks/SymbolicAI/Lean/Serre100/14-formes-quadratiques-composition-gauss.ipynb` ; `MyIA.AI.Notebooks/SymbolicAI/Lean/Serre100/24-hasse-minkowski-principe-local-global.ipynb` |
| Nombres — algébrique | P0 | 1 | `MyIA.AI.Notebooks/SymbolicAI/Lean/Serre100/11-corps-quadratiques-reciprocite-quadratique.ipynb` |
|  | P1 | 3 | `MyIA.AI.Notebooks/SymbolicAI/Lean/Serre100/12-formes-quadratiques-binaires-nombre-classes.ipynb` ; `MyIA.AI.Notebooks/SymbolicAI/Lean/Serre100/14-formes-quadratiques-composition-gauss.ipynb` ; `MyIA.AI.Notebooks/SymbolicAI/Lean/Serre100/27-pell-fermat.ipynb` |
|  | P2 | 4 | `MyIA.AI.Notebooks/SymbolicAI/Lean/Serre100/17-chebotarev-frobenius-types-cycles.ipynb` ; `MyIA.AI.Notebooks/SymbolicAI/Lean/Serre100/18-discriminant-ramification-critere-dedekind.ipynb` ; `MyIA.AI.Notebooks/SymbolicAI/Lean/Serre100/25-groupe-galois-calcule.ipynb` ; `MyIA.AI.Notebooks/SymbolicAI/Lean/Serre100/22-vecteurs-witt-frobenius.ipynb` |
|  | P3 | 3 | `MyIA.AI.Notebooks/SymbolicAI/Lean/Serre100/01-corps-finis-borne-hasse.ipynb` ; `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Langlands/05-szpiro-pasten-2026.ipynb` ; `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Langlands/07-chabauty-kim-iwasawa-python.ipynb` |
| Nombres — analytique | P0 | 3 | `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Riemann200/01-zeta-1859.ipynb` ; `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Riemann200/03-series-rearrangement.ipynb` ; `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Riemann200/13-bernoulli-zeta-negatifs-todd.ipynb` |
|  | P1 | 3 | `MyIA.AI.Notebooks/SymbolicAI/Lean/Serre100/16-fonctions-l-dirichlet-progression-premiers.ipynb` ; `MyIA.AI.Notebooks/SymbolicAI/Lean/Serre100/02-valeurs-zeta-multiples-finies.ipynb` ; `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Riemann200/01-zeta-1859.ipynb` |
|  | P2 | 4 | `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Riemann200/02-formule-explicite.ipynb` ; `MyIA.AI.Notebooks/SymbolicAI/Lean/Serre100/07-zeros-fonctions-l-gaps-gue.ipynb` ; `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Riemann200/12-zeros-simples-ligne-critique.ipynb` ; `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Riemann200/12b-grh-ce-quon-peut-calculer.ipynb` |
|  | P3 | 6 | `MyIA.AI.Notebooks/SymbolicAI/Lean/Serre100/09-congruences-tau-lacunarite-delta.ipynb` ; `MyIA.AI.Notebooks/SymbolicAI/Lean/Serre100/21-operateurs-hecke-formes-modulaires.ipynb` ; `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Langlands/01-formes-modulaires-sl2z-hecke.ipynb` ; `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Langlands/03-chaine-de-modularite-vers-fermat.ipynb` ; `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Langlands/06-operateurs-de-hecke-natif.ipynb` ; `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Riemann200/14-deux-annonces-grh-meme-jour.ipynb` |
| Analyse | P0 | 2 | `MyIA.AI.Notebooks/SymbolicAI/Lean/Analyse/ANALYSE-02-Tao-Lean-Python.ipynb` ; `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Riemann200/03-series-rearrangement.ipynb` |
|  | P1 | 5 | `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Riemann200/04-integrale-riemann.ipynb` ; `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Riemann200/09-riemann-lebesgue-fourier.ipynb` ; `MyIA.AI.Notebooks/SymbolicAI/Lean/Analyse/ANALYSE-02b-Entropie-Shannon-Python.ipynb` ; `MyIA.AI.Notebooks/SymbolicAI/Lean/Analyse/ANALYSE-02b-Entropie-Shannon-CSharp.ipynb` ; `MyIA.AI.Notebooks/SymbolicAI/Lean/Analyse/ANALYSE-02b-Entropie-Shannon-Rust.ipynb` |
|  | P2 | 11 | `MyIA.AI.Notebooks/SymbolicAI/Lean/Analyse/ANALYSE-01-Sendov-Lean-Python.ipynb` ; `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Riemann200/05-sphere-mobius.ipynb` ; `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Riemann200/06-surface-riemann.ipynb` ; `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Riemann200/08-riemann-mapping.ipynb` ; `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Riemann200/10-ondes-riemann.ipynb` ; `MyIA.AI.Notebooks/SymbolicAI/Lean/Analyse/ANALYSE-03-PFR-Lean.ipynb` ; `MyIA.AI.Notebooks/SymbolicAI/Lean/Analyse/ANALYSE-04-PFR-Primitives-Python.ipynb` ; `MyIA.AI.Notebooks/SymbolicAI/Lean/Analyse/ANALYSE-04-PFR-Primitives-CSharp.ipynb` ; `MyIA.AI.Notebooks/SymbolicAI/Lean/Analyse/ANALYSE-04-PFR-Primitives-Rust.ipynb` ; `MyIA.AI.Notebooks/SymbolicAI/Lean/Analyse/ANALYSE-07-Percolation-Critique.ipynb` ; `MyIA.AI.Notebooks/SymbolicAI/Lean/Analyse/ANALYSE-13-Smoothing-Local-Kakeya.ipynb` |
|  | P3 | 7 | `MyIA.AI.Notebooks/SymbolicAI/Lean/Analyse/ANALYSE-05-KLS-Lean-Python.ipynb` ; `MyIA.AI.Notebooks/SymbolicAI/Lean/Analyse/ANALYSE-05b-KLS-Song-Zhang-O1.ipynb` ; `MyIA.AI.Notebooks/SymbolicAI/Lean/Analyse/ANALYSE-06-Sensibilite-2026-Lean-Python.ipynb` ; `MyIA.AI.Notebooks/SymbolicAI/Lean/Analyse/ANALYSE-06b-Sensibilite-2026-Lean.ipynb` ; `MyIA.AI.Notebooks/SymbolicAI/Lean/Analyse/ANALYSE-12-Comptage-Matching-Lean-Python.ipynb` ; `MyIA.AI.Notebooks/SymbolicAI/Lean/Analyse/ANALYSE-14-Euler-Navier-Stokes-Python.ipynb` ; `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Riemann200/12-zeros-simples-ligne-critique.ipynb` |
| Analyse — approfondissements ANALYSE-14 | P3 bis | 3 | `MyIA.AI.Notebooks/SymbolicAI/Lean/Analyse/ANALYSE-14b-Lire-Ecoulement-Python.ipynb` ; `MyIA.AI.Notebooks/SymbolicAI/Lean/Analyse/ANALYSE-14c-Certificats-Chaine-Euler-Python.ipynb` ; `MyIA.AI.Notebooks/SymbolicAI/Lean/Analyse/ANALYSE-14d-Chronologie-Navier-Stokes-Python.ipynb` |
| Géométrie | P0 | 2 | `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Geometry/Geometry-01-From-Figure-To-Equation-Python.ipynb` ; `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Geometry/Lean-38-Capstone-Geometry-Lean-Python.ipynb` |
|  | P1 | 3 | `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Geometry/Geometry-02-From-Equation-To-Proof-Python.ipynb` ; `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Geometry/Geometry-02b-Saturation-Nullstellensatz-Python.ipynb` ; `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Geometry/Geometry-03-Wu-Method-Python.ipynb` |
|  | P2 | 5 | `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Geometry/Geometry-03b-Ritt-Decomposition-Python.ipynb` ; `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Geometry/Geometry-04-DD-AR-Python.ipynb` ; `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Geometry/Geometry-04-DD-AR-CSharp.ipynb` ; `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Geometry/Geometry-04b-IMO-AG-30-Python.ipynb` ; `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Geometry/Geometry-05-Pont-Formel-Python.ipynb` |
|  | P3 | 8 | `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Riemann200/07-geometrie-riemannienne.ipynb` ; `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Riemann200/15-espace-tangent-par-les-courbes.ipynb` ; `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Riemann200/05-sphere-mobius.ipynb` ; `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Riemann200/08-riemann-mapping.ipynb` ; `MyIA.AI.Notebooks/SymbolicAI/Lean/Noeuds/KNOTS-04-Geometrie-Hyperbolique-Python.ipynb` ; `MyIA.AI.Notebooks/SymbolicAI/Lean/Noeuds/KNOTS-06-Empilements-Cercles-Python.ipynb` ; `MyIA.AI.Notebooks/SymbolicAI/Lean/Noeuds/KNOTS-06-Empilements-Cercles-CSharp.ipynb` ; `MyIA.AI.Notebooks/SymbolicAI/Lean/Noeuds/KNOTS-07-Feuilletages-Godbillon-Vey-Python.ipynb` |
| Topologie et catégories | P0 | 0 | VIDE |
|  | P1 | 2 | `MyIA.AI.Notebooks/SymbolicAI/Lean/Grothendieck/GROTH-01-Categories-Mathlib-Lean.ipynb` ; `MyIA.AI.Notebooks/SymbolicAI/Lean/Serre100/04-lemme-yoneda-categories-finies.ipynb` |
|  | P2 | 3 | `MyIA.AI.Notebooks/SymbolicAI/Lean/Grothendieck/GROTH-03-Atelier-Python.ipynb` ; `MyIA.AI.Notebooks/SymbolicAI/Lean/Grothendieck/GROTH-04-Companion-Lean.ipynb` ; `MyIA.AI.Notebooks/SymbolicAI/Lean/Serre100/03-cohomologie-cech-espaces-finis.ipynb` |
|  | P3 | 2 | `MyIA.AI.Notebooks/SymbolicAI/Lean/Grothendieck/GROTH-08-Stacks-Enonce-Faux-Python.ipynb` ; `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Riemann200/11-riemann-roch.ipynb` |
| Nœuds | P0 | 2 | `MyIA.AI.Notebooks/SymbolicAI/Lean/Noeuds/KNOTS-01-Conway-Proofs-Lean-Python.ipynb` ; `MyIA.AI.Notebooks/SymbolicAI/Lean/Noeuds/KNOTS-03-Companion-Formel-Lean-Python.ipynb` |
|  | P1 | 2 | `MyIA.AI.Notebooks/SymbolicAI/Lean/Noeuds/KNOTS-02-Invariants-Python.ipynb` ; `MyIA.AI.Notebooks/SymbolicAI/Lean/Noeuds/KNOTS-01-Conway-Proofs-Lean-Python.ipynb` |
|  | P2 | 3 | `MyIA.AI.Notebooks/SymbolicAI/Lean/Noeuds/KNOTS-03-Companion-Formel-Lean-Python.ipynb` ; `MyIA.AI.Notebooks/SymbolicAI/Lean/Noeuds/KNOTS-05-Dynamique-Tresses-Python.ipynb` ; `MyIA.AI.Notebooks/SymbolicAI/Lean/Noeuds/KNOTS-05-Dynamique-Tresses-CSharp.ipynb` |
|  | P3 | 4 | `MyIA.AI.Notebooks/SymbolicAI/Lean/Noeuds/KNOTS-04-Geometrie-Hyperbolique-Python.ipynb` ; `MyIA.AI.Notebooks/SymbolicAI/Lean/Noeuds/KNOTS-06-Empilements-Cercles-Python.ipynb` ; `MyIA.AI.Notebooks/SymbolicAI/Lean/Noeuds/KNOTS-06-Empilements-Cercles-CSharp.ipynb` ; `MyIA.AI.Notebooks/SymbolicAI/Lean/Noeuds/KNOTS-07-Feuilletages-Godbillon-Vey-Python.ipynb` |

### Synthèse et angles morts

| Théorie | Paliers proposés | Nb de fichiers distincts placés | Paliers entièrement vides | Autres trous nommés |
|---|---:|---:|---:|---|
| Groupes et actions | 4 | 11 | 1 (P0) | rampe des définitions et morphismes élémentaires |
| Anneaux et corps | 4 | 17 | 1 (P0) | anneaux, morphismes, idéaux et quotients généraux |
| Théorie de Galois | 4 | 7 | 0 | la correspondance est introduite en P1, le calcul du groupe emprunte ses exemples à Serre100 |
| Algèbre linéaire | 4 | 5 | 1 (P2) | produit scalaire, spectral et formes canoniques ; **capstones applicatifs sans accès complet** |
| Théorie des nombres — élémentaire | 4 | 14 | 0 | hommages et illustrations encore seuls à P2–P3 |
| Théorie des nombres — algébrique | 4 | 11 | 0 | entiers algébriques et anneaux d'entiers généraux |
| Théorie des nombres — analytique | 4 | 15 | 0 | introduction autonome à la théorie analytique |
| **Théorie des nombres — trois branches, dédoublonnée** | **12 paliers de branche** | **37** | **0** | illustrations encore seules à P2–P3 |
| Analyse | 4 | 28 | 0 | parcours progressif limites–continuité–dérivation ; 7 carnets périphériques hors escalier |
| Géométrie | 4 | 18 | 0 | variétés différentielles ; rampe de géométrie hyperbolique |
| Topologie et catégories | 4 | 7 | 1 (P0) | première topologie générale ; sites et faisceaux abordés hors de cette sélection, topos et schémas à prolonger |
| Nœuds | 4 | 9 | 0 | groupe fondamental/groupe de nœud ; première marche indépendante du récit |

Deux accès restent particulièrement incomplets. En **algèbre linéaire**, des applications avancées s’appuient sur un palier spectral encore à construire. En **topologie et catégories**, les exemples de sites et de faisceaux supposent des notions de topologie générale. Les groupes, les anneaux et les corps ont eux aussi un premier palier vide dans cette sélection, malgré de nombreux exemples intermédiaires. En **théorie de Galois**, on peut maintenant partir des racines et atteindre le problème inverse.

### Commandes de reproduction des comptes d'inventaire

Ces commandes reproduisent les comptes **par sous-série**, indépendamment de la proposition de paliers. Elles se lancent depuis la racine du clone, à la révision mesurée ci-dessus. Elles utilisent les chemins du 3 décembre 2026. Pour une révision ultérieure, tenez compte des déplacements indiqués après la table.

```bash
rev=1cdc867124f3
for sous in Serre100 Analyse Riemann200 Grothendieck Geometry Noeuds Langlands Galois LINEAR; do
  printf '%s=' "$sous"
  git ls-tree -r --name-only "$rev" \
    -- "MyIA.AI.Notebooks/SymbolicAI/Lean/$sous" \
    | grep '\.ipynb$' | grep -v '_en\.ipynb$' | wc -l
done
```

Résultat à la révision mesurée, comparé au compte de référence de l'Epic #30001 :

| Sous-série | Compte mesuré | Compte de référence | Écart |
|---|---:|---:|---:|
| Serre100 | 34 | 34 | 0 |
| Analyse | 27 | 27 | 0 |
| Riemann200 | 16 | 16 | 0 |
| Grothendieck | 10 | 10 | 0 |
| Geometry | 9 | 9 | 0 |
| Noeuds | 9 | 9 | 0 |
| Langlands | 7 | 7 | 0 |
| Galois | 2 | 2 | 0 |
| LINEAR | 2 | 2 | 0 |
| **Total** | **116** | **116** | **0** |

#### Refaire l’inventaire après les déplacements de séries

Le tableau rapproche le relevé historique du 3 décembre et celui du 21 décembre sur les mêmes dossiers. La comparaison porte sur les chemins des carnets, y compris les versions en plusieurs langages. Elle ne mesure ni le nombre de notions introduites ni le nombre de paliers couverts. Ainsi, les deux nouvelles entrées de Galois ouvrent un chemin vers un problème déjà présent, tandis qu’un transfert de carnet peut augmenter l’effectif d’un dossier sans ajouter de leçon au dépôt.

| Dossier | 3 décembre 2026 | 21 décembre 2026 |
|---|---:|---:|
| Serre100 | 34 | 34 |
| Analyse | 27 | 34 |
| Riemann200 | 16 | 18 |
| Grothendieck | 10 | 19 |
| Geometry | 9 | 13 |
| Noeuds | 9 | 14 |
| Langlands | 7 | 7 |
| Galois | 2 | 5 |
| LINEAR devenu AlgebreLineaire | 2 | 2 |
| **Ensemble des neuf dossiers** | **116** | **146** |

```bash
rev=6aa60e683b171cee788bbf7d4ba17b97e6770828
for dir in \
  SymbolicAI/Lean/Serre100 SymbolicAI/Lean/Analyse \
  SciencesCalcul/Mathematiques/Riemann200 SymbolicAI/Lean/Grothendieck \
  SciencesCalcul/Mathematiques/Geometry SymbolicAI/Lean/Noeuds \
  SciencesCalcul/Mathematiques/Langlands SciencesCalcul/Mathematiques/Galois \
  SciencesCalcul/Mathematiques/AlgebreLineaire; do
  printf '%s=' "$dir"
  git ls-tree -r --name-only "$rev" -- "MyIA.AI.Notebooks/$dir/" |
    grep '\.ipynb$' | grep -v '_en\.ipynb$' | wc -l
done
```

Les comptes par palier proviennent de la table détaillée ci-dessus ; leur reproduction consiste à dédupliquer les chemins par théorie et à vérifier chaque chemin à la révision où il figure. Pour la sélection du 21 décembre, utilisez `6aa60e683b17` dans la commande suivante. Pour les fichiers historiques, utilisez :

```bash
git cat-file -e 1cdc867124f3:'<chemin-du-carnet>'
```
