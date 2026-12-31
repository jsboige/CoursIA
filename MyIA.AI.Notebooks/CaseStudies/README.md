---
pagetitle: "CaseStudies - Études de cas interdisciplinaires"
---

<!-- CATALOG-STATUS
series: CaseStudies
pedagogical_count: 13
breakdown: Reseau-Electrique-Intelligent=4, root=3, Audit-Algorithme=2, Diagnostic-Medical=2, Planification-Oncologie=2
maturity: BETA=10, ALPHA=3
-->

Le marqueur `CATALOG-STATUS` présente le décompte agrégé des carnets. Les études de cas combinent des outils hétérogènes en Python : résolution de contraintes avec Z3 et OR-Tools, recherche A*, algorithmes génétiques, graphes de connaissances avec rdflib, modélisation probabiliste avec Pyro et explicabilité d'un modèle scikit-learn par SHAP et LIME. Les carnets utilisent le noyau Python et peuvent être exécutés avec Jupyter (`jupyter nbconvert --execute --inplace <carnet.ipynb>`) ou via le serveur MCP Jupyter.

**Régénération du marqueur** : `catalog-cron.yml` (cron quotidien 03:37 UTC sur `main`, commit `[skip ci]` par `github-actions[bot]`) — le bloc ci-dessus est régénéré automatiquement, ne pas le modifier manuellement sur une branche feature (catalog-pr-hygiene R1).

[← Notebooks](../README.md) | [↑ ..](../README.md) | [→ QuantConnect](../QuantConnect/README.md)

> **Heuristique de navigation** : si le notebook combine `z3-solver`, `ortools`, `rdflib`, `pyro-ppl` → ce hub (interdisciplinaire). Si le notebook commence par `import openai` → [`GenAI/CaseStudies/`](../GenAI/CaseStudies/README.md) (4 cas agentiques GenAI : Barbie-Schreck, Fort-Boyard, Medical-Chatbot, Recipe-Maker). Voir [issue #13581 AC7](https://github.com/jsboige/CoursIA/issues/13581) pour la clarification des deux crans `CaseStudies/`.

Études de cas interdisciplinaires combinant plusieurs domaines de l'IA dans des projets appliqués.

**Prototype complémentaire — planification révisable.** [Boucle révisable](boucle_revisable.py) compose observation, croyance de disponibilité et planification avec l'adaptateur Fast Downward de la série SymbolicAI/Planners. Une perturbation contrôlée permet de comparer un plan figé à une replanification. Le scénario est déterministe et construit pour illustrer la révision : il ne démontre pas une amélioration générale, et le remplacement de la croyance n'est pas une révision AGM. Depuis la racine du dépôt, exécuter `python MyIA.AI.Notebooks/CaseStudies/boucle_revisable.py` avec Fast Downward installé ; le résultat indique les tâches terminées, les tentatives et les appels au planificateur. Chaque action d'un plan est tentée une seule fois, sans nouvel essai : le compte des tentatives est donc le même dans les deux bras, et la comparaison se lit sur les tâches terminées et sur les appels au planificateur. Le carnet [05 — Prototype complémentaire : la boucle révisable](CaseStudy-05-Boucle-Revisable-Python.ipynb) porte cette démonstration de bout en bout, avec ses sorties : il importe le module sans le recopier, joue les deux bras, rend lisible le journal d'événements (observation, révision, actions), éprouve quatre cas du solveur et vérifie les quatre propriétés mesurées. Le numéro 05 le place à la suite de l'arc 01–04 sans l'y intégrer : ce n'est ni un devoir ni un gabarit étudiant. La [version C#](CaseStudy-05-Boucle-Revisable-CSharp.ipynb) · [version Rust](CaseStudy-05-Boucle-Revisable-Rust.ipynb) rejoue le même scénario en .NET : le module [`BoucleRevisable.cs`](BoucleRevisable.cs) porte la boucle, il invoque Fast Downward par l'adaptateur C# de la série Planners, et des assertions comparent les valeurs obtenues à celles du carnet Python.

La force des études de cas réside dans leur capacité à **fusionner les techniques apprises en silos** : un solveur SMT (Search), un algorithme génétique (Sudoku), une ontologie OWL (SemanticWeb) et un modèle bayésien (Probas) ne valent pas grand chose isolément face à une question réelle. C'est leur combinaison, orchestrée autour d'un problème métier (diagnostic médical, protocole oncologique, dispatch énergétique), qui transforme un catalogue d'outils en **système décisionnel cohérent**. Les études de cas illustrent ce passage : les premières composent des techniques complémentaires pour construire un système, tandis que l'audit examine les décisions d'un modèle existant.

## À qui s'adresse cette série

Cette série s'adresse aux **étudiants en fin de cycle** (M1/M2 ou équivalent ingénieur) ayant déjà parcouru les séries fondamentales (Search, SymbolicAI, Probas, SemanticWeb, ML). Elle constitue typiquement un **devoir de contrôle continu intégrateur** ou un projet de groupe couvrant plusieurs paradigmes IA dans un même livrable. La pédagogie privilégie l'**autonomie** : chaque projet propose un template étudiant minimal et une solution de référence pour autoévaluation.

Les profils types visés :

- Étudiants en informatique ou IA construisant un portefeuille de projets multi-paradigmes
- Développeurs/data scientists explorant l'intégration de techniques hétérogènes (symbolique + probabiliste)
- Enseignants cherchant des **devoirs d'intégration** mobilisant 3-4 séries du cursus

## Pourquoi des études de cas interdisciplinaires ?

L'IA réelle ne fonctionne quasi-jamais avec un seul paradigme. Un assistant diagnostic exploite à la fois des **règles symboliques** (contre-indications absolues), des **modèles probabilistes** (incertitude sur les symptômes), des **algorithmes de recherche** (exploration de l'arbre de diagnostics) et des **contraintes formelles** (validation par solveur). Réduire ce problème à une seule technique conduit à des systèmes brittle (règles only), opaques (deep learning only) ou inutilisables (probabiliste only sans contraintes dures).

### Le principe d'intégration

| Couche | Rôle | Techniques | Exemple OncoPlan |
|--------|------|-----------|------------------|
| **Connaissances métier** | Représenter le domaine | Ontologies OWL, règles | Médicaments, interactions, contre-indications |
| **Contraintes dures** | Filtrer l'impossible | CSP, SMT, OR-Tools | Doses cumulées, délais entre cures |
| **Incertitude** | Modéliser l'aléatoire | Bayésien, Pyro, Infer.NET | Réponse patient, toxicité prédite |
| **Optimisation** | Choisir la meilleure option | A*, génétique, RL | Calendrier optimal de cures |
| **Décision finale** | Synthèse et explication | Workflow, scoring | Recommandation justifiée au clinicien |

Une seule couche ne suffit pas, et l'**ordre de composition** importe : on filtre avant d'optimiser, on modélise l'incertitude avant de valider sous contraintes. Les études de cas matérialisent ces patterns d'architecture.

Le pipeline ci-dessous rend visible cet ordre : chaque couche alimente la suivante, et l'inverser produit un système soit trop rigide (contraintes avant connaissance du domaine), soit trop flou (décision avant modélisation de l'incertitude).

```mermaid
flowchart TD
    L1["<b>1 · Connaissances métier</b><br/>représenter le domaine<br/>Ontologies OWL · règles"]
    L2["<b>2 · Contraintes dures</b><br/>filtrer l'impossible<br/>CSP · SMT · OR-Tools"]
    L3["<b>3 · Incertitude</b><br/>modéliser l'aléatoire<br/>Bayésien · Pyro · Infer.NET"]
    L4["<b>4 · Optimisation</b><br/>choisir la meilleure option<br/>A* · génétique · RL"]
    L5(("<b>5 · Décision finale</b><br/>synthèse + explication<br/>workflow · scoring"))
    L1 --> L2
    L2 --> L3
    L3 --> L4
    L4 --> L5
```

### Le pattern "twin numérique"

Les projets médicaux et le réseau électrique reposent sur un **modèle simulé** : un objet logiciel qui représente l'état d'un système — état clinique du patient ou réseau électrique — et réagit à des interventions (diagnostic proposé, traitement appliqué, dispatch injecté). Ce pattern, appelé **jumeau numérique** (digital twin), est devenu central en santé numérique, en industrie 4.0 et en simulation environnementale. L'apprendre sur 10 patients diabétiques (Diagnostic-Medical-Python), un cas oncologique (Planification-Oncologie-Python) ou un réseau électrique sous incertitude (Reseau-Electrique-Intelligent) prépare directement aux applications professionnelles.

## Comment lire ce README — découverte

Le principe [« Choisir sa vitesse de lecture »](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture) distingue parcours principal, approfondissements et prolongements de recherche.

- **Vous découvrez** : partez du parcours principal et choisissez le projet dont vous avez déjà les prérequis — chaque étude de cas est autonome, aucun ordre n'est imposé entre elles. Les deux entrées les plus légères en prérequis sont l'**Audit d'algorithme** (un modèle supervisé déjà entraîné) et le **Diagnostic Médical** (recherche informée et CSP/Z3).
- **Vous approfondissez** : travaillez le template étudiant (`student/`) puis confrontez-le à la solution de référence (`solution/`) ; les exercices d'extension de chaque projet prolongent le pipeline au-delà du barème (voir [Approfondissements](#approfondissements--les-exercices-dextension)).
- **Vous cherchez des prolongements** : consultez [Pour aller plus loin](#pour-aller-plus-loin) pour les directions de recherche (MDP, LLM en boucle, multi-agent) et la cartographie des paradigmes mobilisés par série.

## Structure

```text
CaseStudies/
├── Diagnostic-Medical/    # Système de diagnostic multi-contraintes (A*, génétique, Z3)
│   ├── README.md          # Fiche projet
│   ├── subject.md         # Sujet du devoir (CC1)
│   ├── student/           # Template étudiant
│   ├── solution/          # Solution de référence
│   └── data/              # Données de test (patients.csv, 10 patients diabète type 2)
├── Planification-Oncologie/     # Planification oncologique (CSP, Pyro probabiliste, ontologie, bonus smart contract)
│   ├── README.md          # Fiche projet
│   ├── subject.md         # Sujet du devoir (CC2)
│   ├── student/           # Template étudiant
│   ├── solution/          # Solution de référence
│   └── data/              # Données patients oncologie (patients_oncology.csv)
├── Reseau-Electrique-Intelligent/      # Dispatch énergétique sous incertitude (CP-SAT, bayésien, multi-objectif)
│   ├── README.md          # Fiche projet
│   ├── subject.md         # Sujet du devoir (CC3)
│   ├── student/           # Template étudiant
│   └── solution/          # Solution de référence (3 centrales, 6 heures, réseau jumeau)
├── Audit-Algorithme/      # Audit d'un scoring de crédit (équité par sous-groupe, SHAP, LIME, contrefactuel, verdict)
│   ├── README.md          # Fiche projet
│   ├── subject.md         # Énoncé du cas (dossier d'audit à instruire)
│   ├── student/           # Template étudiant (3 exercices)
│   ├── solution/          # Solution de référence (dossier complet, sorties exécutées)
│   └── data/              # Données synthétiques (demandes_credit.csv + générateur à graine fixe)
└── requirements.txt       # Dépendances communes
```

## Parcours principal — les quatre études de cas

Chaque étude de cas est autonome : aucune n'exige d'avoir fait une autre, et le choix se fait par les prérequis. Le fil commun dépasse les outils — aucun paradigme ne suffit seul, et la compétence visée est la **composition ordonnée** (filtrer l'impossible, modéliser l'incertitude, puis optimiser) plutôt que la maîtrise isolée d'un solveur. Chaque projet se déroule sur le template étudiant puis la solution de référence (~3-4 h).

| # | Étude de cas | Ce qu'on y apprend | Public et prérequis | Pour approfondir |
|---|---|---|---|---|
| 01 | [Diagnostic Médical](Diagnostic-Medical/README.md) | Composer quatre briques qui répondent à quatre facettes distinctes du problème — classer (agent à base de règles), chercher (A*), calibrer (algorithme génétique), vérifier (Z3) — en un pipeline d'aide à la décision appliqué au diabète de type 2. | Search Part 1 (recherche informée) et Part 2 (CSP/Z3) ; Python. | Exercices d'extension : score de risque composite, heuristique A* alternative, contraintes d'interaction médicamenteuse (voir Approfondissements). |
| 02 | [Oncology Planning](Planification-Oncologie/README.md) | Placer la frontière entre le déterministe — ontologie des chimiothérapies, planification CSP — et le probabiliste — inférence Pyro du profil de toxicité — pour construire un jumeau numérique patient et simuler des scénarios « et si ? » (dose, report). | Probas (inférence bayésienne) ; idéalement Planners (CP-SAT). | Exercices d'extension : ontologie RDFLib étendue, sensibilité au prior, journal d'audit du smart contract (voir Approfondissements). |
| 03 | [SmartGrid Energy](Reseau-Electrique-Intelligent/README.md) | Composer dans le bon ordre — dispatch faisable (CP-SAT), puis risque de défaillance (bayésien), puis arbitrage (multi-objectif coût/CO2) — un unit commitment sous incertitude renouvelable, et lire un compromis de type Pareto. | Planners (CP-SAT/OR-Tools) et Probas (risque bayésien) ; Python. | Exercices d'extension : réserve tournante n-1, sensibilité au prior, équité territoriale (voir Approfondissements). |
| 04 | [Audit d'algorithme](Audit-Algorithme/README.md) | Instruire le dossier d'un système qui décide : mesurer l'équité de fait par sous-groupe à seuil identique, expliquer les décisions par SHAP puis LIME, éprouver un refus par contrefactuel, et rendre un verdict contre des seuils déclarés **avant** la mesure — y compris que le modèle ne reçoit jamais l'attribut sensible et reproduit pourtant l'écart. | Un modèle supervisé déjà entraîné (classification) ; Python, pandas. | Exercices : disparate impact recalculé par une voie indépendante, explication d'un second dossier, note de limites chiffrée (voir Approfondissements). |

### Diagnostic Médical

Système de diagnostic médical combinant recherche informée (A*), algorithmes génétiques, et validation par contraintes (Z3). Application au diabète de type 2 avec 10 patients de test.

- **Technologies** : Python, z3-solver, heapq, pandas
- **Concepts** : Recherche A*, algorithmes génétiques, CSP, validation par contraintes

[README complet](Diagnostic-Medical/README.md) | notebooks (student + solution) | ~3-4h

### Oncology Planning (OncoPlan)

Protocole oncologique adaptatif combinant IA symbolique (ontologie, CSP/OR-Tools) et programmation probabiliste (Pyro) pour l'aide à la décision en oncologie. Modèle de jumeau numérique patient.

- **Technologies** : Python, pyro-ppl, ortools, pandas
- **Concepts** : Ontologies, planification CSP, inférence bayésienne, programmation probabiliste

[README complet](Planification-Oncologie/README.md) | notebooks (student + solution) | ~3-4h

### SmartGrid Energy

Ordonnancement de la production électrique (unit commitment) sous incertitude renouvelable, combinant programmation par contraintes (OR-Tools CP-SAT), inférence bayésienne du risque de défaillance et optimisation multi-objectif (coût + CO2 + risque). Jumeau numérique d'un réseau à 3 centrales sur 6 heures.

- **Technologies** : Python, ortools (CP-SAT), numpy
- **Concepts** : Unit commitment NP-difficile, modèle bayésien de l'incertitude, optimisation multi-objectif, architecture en couches (filtrer > modéliser > optimiser)

[Sujet](Reseau-Electrique-Intelligent/subject.md) | notebooks (student + solution) | ~3-4h

### Audit d'algorithme

Dossier d'audit d'un scoring de crédit synthétique : mesure de l'équité par sous-groupe (taux d'acceptation, TPR, FPR, disparate impact), attributions globales SHAP et par groupe, explication locale LIME d'un refus contesté, contrefactuel sur une variable actionnable, verdict calculé contre des critères posés avant la mesure, et limites chiffrées. Le cas exerce le geste que les trois autres n'exercent pas : juger un système au lieu d'en construire un.

- **Technologies** : Python, scikit-learn, shap, lime, pandas
- **Concepts** : disparité démographique et égalité des chances, discrimination par proxy, attribution additive, explication locale, contrefactuel, audit comme document opposable

[README complet](Audit-Algorithme/README.md) | [énoncé](Audit-Algorithme/subject.md) | notebooks (student + solution) | ~3-4h

## Approfondissements — les exercices d'extension

Chaque projet laisse en squelette dans son notebook étudiant des exercices d'extension, au-delà du barème principal : ils transforment le pipeline livré en objet d'expérimentation personnelle.

| Étude de cas | Exercices d'extension |
|---|---|
| [Diagnostic Médical](Diagnostic-Medical/README.md) | Un **score de risque composite** agrégeant plusieurs facteurs cliniques au-delà de la règle de classification ; une **heuristique alternative pour A\*** comparée à celle du carnet, avec l'effet mesuré sur le nombre de nœuds explorés ; des **contraintes d'interaction médicamenteuse** ajoutées au solveur Z3 pour enrichir la validation formelle du protocole. |
| [Oncology Planning](Planification-Oncologie/README.md) | L'**ontologie médicamenteuse étendue** (RDFLib) avec de nouveaux traitements et interactions, puis re-vérification de la prescription ; la **sensibilité au prior** du profil patient dans l'inférence Pyro (comment évolue la probabilité d'adaptation) ; le **journal d'audit du smart contract** bonus pour rendre le calendrier de cures auditable. |
| [SmartGrid Energy](Reseau-Electrique-Intelligent/README.md) | La **réserve tournante n-1** — couvrir la perte de la plus grosse centrale en service ; la **sensibilité au prior** — le risque quand l'incertitude renouvelable est divisée ou multipliée par 2 ; l'**équité territoriale** comme troisième objectif, évitant de concentrer les centrales polluantes sur une région. |
| [Audit d'algorithme](Audit-Algorithme/README.md) | Le **disparate impact recalculé** par une voie indépendante (compteurs d'acceptation seuls) puis confronté au tableau ; l'**explication d'un second dossier** — un refus justifié cette fois — et ce qu'elle change à la lecture du premier ; la **note de limites chiffrée**, trois limites appuyées chacune sur une mesure produite par le carnet. |

La méthode recommandée sur l'ensemble du parcours se joue en trois phases : (1) comprendre la solution de référence, (2) implémenter le template en s'appuyant sur les tests unitaires quand le cas en fournit, (3) étendre avec les exercices ci-dessus puis des variantes personnelles. Le template reste exécutable de bout en bout grâce aux stubs conformes (règle C.1 : `pass`, `return None`, jamais d'erreur volontaire).

Les prolongements de recherche — reformuler OncoPlan en MDP, boucler un LLM, faire délibérer plusieurs agents — relèvent de [Pour aller plus loin](#pour-aller-plus-loin) : ce sont des directions après la série, pas des activités du devoir.

## Installation

```bash
pip install -r requirements.txt
```

Dépendances principales : numpy, pandas, matplotlib, seaborn, z3-solver, pyro-ppl, ortools, scikit-learn, shap, lime

## Objectifs d'apprentissage

À l'issue de cette série, l'étudiant est capable de :

### Compétences techniques

- **Concevoir une architecture IA hybride** combinant raisonnement symbolique (règles, ontologies, contraintes) et apprentissage statistique (modèles probabilistes, optimisation évolutionnaire)
- **Modéliser un domaine métier** avec un vocabulaire formel (classes, propriétés, axiomes) sans confondre représentation et inférence
- **Décomposer un problème complexe** en sous-problèmes adressés par la technique la plus adaptée (filtrage par contraintes, recherche heuristique, inférence bayésienne)
- **Composer plusieurs solveurs** (Z3, OR-Tools, Pyro, A*) dans un pipeline cohérent où la sortie de l'un alimente l'autre
- **Valider un système décisionnel** sur des cas réels (patients diabétiques, protocoles oncologiques) avec métriques de qualité et explicabilité

### Compétences méthodologiques

- **Identifier les couches d'un système IA** (données -> connaissances -> contraintes -> modèles -> décision) et leur ordre de composition
- **Choisir entre approches déterministes et probabilistes** selon que les contraintes sont absolues ou négociables
- **Justifier le recours à l'IA hybride** plutôt qu'à un seul paradigme : robustesse, explicabilité, conformité réglementaire
- **Documenter un projet IA interdisciplinaire** : architecture, choix algorithmiques, limites connues, périmètre de validation

### Compétences applicatives (domaine médical)

- **Manipuler des données patient** (CSV structurées, anonymisation, intégrité des CSP)
- **Encoder un protocole thérapeutique** sous forme d'ontologie + contraintes (délais, doses, interactions)
- **Estimer une incertitude clinique** via inférence bayésienne stochastique variationnelle (`pyro.infer.SVI` + `Trace_ELBO` en Pyro)
- **Construire un jumeau numérique** simulant la réaction d'un patient à une intervention

## Concepts clés transversaux

Cette série consolide six concepts qui reviennent dans tous les systèmes IA appliqués modernes :

| Concept | Définition | Manifestation dans CaseStudies | Cours connexes |
|---------|------------|--------------------------------|----------------|
| **Architecture hybride** | Pipeline combinant techniques symboliques et statistiques | Diagnostic : A* + GA + Z3 / OncoPlan : Ontologie + CSP + Pyro / SmartGrid : CP-SAT + Bayésien + multi-objectif | [SymbolicAI](../SymbolicAI/README.md), [Probas](../Probas/README.md) |
| **Jumeau numérique** | Modèle logiciel d'un objet/personne/système réagissant à des interventions | Modèle patient (état, paramètres bio, réponse au traitement) / réseau électrique (charge, pannes) | [RL](../ML/ApprentissageParRenforcement/README.md), [Probas](../Probas/README.md) |
| **Knowledge engineering** | Formalisation explicite des connaissances métier en classes/règles | Ontologie oncologique, règles de diagnostic | [SemanticWeb](../SymbolicAI/SemanticWeb/README.md) |
| **Inférence sous contraintes** | Résolution conjointe d'un problème avec contraintes dures et incertitudes | OncoPlan : calendrier valide ET probable | [Search](../Search/README.md), [SymbolicAI/Tweety](../SymbolicAI/Tweety/README.md) |
| **Décision sous incertitude** | Choisir entre options avec résultats probabilistes et regret asymétrique | OncoPlan : adapter ou non un protocole / SmartGrid : dispatch sous risque de panne | [Probas](../Probas/README.md), [GameTheory](../GameTheory/README.md) |
| **Audit et équité algorithmique** | Éprouver un système qui décide : mesurer la disparité par sous-groupe, expliquer chaque décision, statuer contre des seuils posés avant la mesure | Audit : TPR et FPR par groupe, disparate impact, SHAP global et local, LIME, contrefactuel, verdict calculé | [ML](../ML/README.md), [Probas](../Probas/README.md) |

Ces concepts ne sont pas exclusifs au domaine médical : on les retrouve à l'identique en **finance algorithmique** (jumeau de marché + contraintes réglementaires + signaux probabilistes), **logistique** (jumeau de flotte + planification + prévisions) et **maintenance prédictive** (jumeau équipement + règles métier + Bayésien). Le choix du médical est pédagogique : domaine riche en contraintes formelles et en incertitude irréductible.

## Pour aller plus loin

### Articles de référence

- **Khan et al. (2021)** - *Hybrid AI for Clinical Decision Support: A Survey* — panorama des architectures hybrides en santé numérique
- **Goodall et al. (2022)** - *Digital Twins in Healthcare: Trends, Applications, and Implementation Challenges* — état de l'art jumeaux numériques patient
- **Hooker (2012)** - *Integrated Methods for Optimization* — fondements de la composition CP/SAT/MILP utilisée en OncoPlan
- **Bingham et al. (2019)** - *Pyro: Deep Universal Probabilistic Programming* — paper de référence pour la couche probabiliste

### Extensions possibles

| Extension | Description | Techniques mobilisées |
|-----------|-------------|----------------------|
| **Apprentissage par renforcement** | Formuler OncoPlan en MDP : état patient -> action protocole -> récompense survie | PPO, DQN ([RL](../ML/ApprentissageParRenforcement/README.md) notebooks 5-6) |
| **LLM en boucle** | Utiliser un LLM pour générer des hypothèses diagnostiques, valider par Z3 | [Sudoku](../Sudoku/README.md) notebook 17, Semantic Kernel |
| **Multi-agent** | Plusieurs médecins virtuels délibèrent (diagnostic, prescription, monitoring) | [RL](../ML/ApprentissageParRenforcement/README.md) notebook 6, [GameTheory](../GameTheory/README.md) |
| **Explicabilité** | Générer une trace narrative des décisions ontologie + contraintes + Bayésien | [SymbolicAI](../SymbolicAI/README.md), Tweety argumentation |
| **Federated learning** | Entraînement réparti entre hôpitaux sans partage des données patient | Adaptation [ML](../ML/README.md), considérations RGPD |

### Aspects éthiques et réglementaires

Les systèmes IA appliqués au domaine médical sont soumis à des contraintes légales (RGPD, AI Act européen, FDA aux US) et éthiques (explicabilité, biais, responsabilité). Les projets de cette série sont **académiques** : ils utilisent des données synthétiques ou anonymisées et ne sont pas destinés à un usage clinique. Toute transposition réelle exigerait :

- Validation clinique sur cohorte représentative et publication peer-reviewed
- Certification dispositif médical (Classes I-IV selon risque)
- Audit éthique (CER, CNIL pour les données patient en France)
- Explicabilité documentée de chaque décision automatisée

Ces dimensions sont abordées en survol dans les notebooks médicaux mais méritent un module dédié pour une formation professionnelle complète. La quatrième — l'explicabilité documentée de chaque décision automatisée — est traitée pour elle-même par [Audit d'algorithme](Audit-Algorithme/README.md), sur un scoring de crédit synthétique : le dossier y mesure la disparité par sous-groupe, explique les décisions, et rend un verdict contre des seuils déclarés avant la mesure. La validation clinique et la certification, elles, restent hors du périmètre de la série.

## Conclusion

Cette série se veut un **capstone intégré** : le moment où les techniques apprises en silo au fil du cursus — la recherche heuristique de la série Search, les contraintes formelles de SymbolicAI, l'inférence bayésienne de Probas — cessent d'être des objets d'étude isolés pour devenir les couches d'un même système décisionnel. Trois études de cas l'illustrent sous trois angles complémentaires : le **Diagnostic Médical** comme problème de *classification* (recherche dans l'espace des diagnostics + validation par contraintes Z3), l'**Oncology Planning** comme problème d'*optimisation* (planification CP-SAT + modèle probabiliste de réponse patient), et le **SmartGrid Energy** comme problème de *décision multi-objectif sous incertitude* (dispatch CP-SAT + modèle bayésien du risque de panne). La quatrième, l'**Audit d'algorithme**, se place en face d'un système déjà construit : elle mesure ses décisions par sous-groupe et rend un verdict contre des seuils déclarés avant la mesure.

### Ce que vous avez appris

L'arc pédagogique parcourt trois idées qui se renforcent :

- **L'architecture hybride est une composition ordonnée, pas une juxtaposition.** On filtre l'impossible (contraintes dures) avant d'optimiser, on modélise l'incertitude (bayésien) avant de décider. L'ordre des couches est lui-même une décision de conception — l'inverser produit un système soit trop rigide, soit trop flou.
- **Le jumeau numérique est un pattern réutilisable.** Modéliser un patient qui *réagit* à une intervention (et non un patient statique) transforme la planification en expérimentation sûre. Ce schéma, appris sur un cas oncologique, se transpose à la finance (jumeau de marché), à la logistique (jumeau de flotte), à la maintenance prédictive.
- **Le knowledge engineering fait le pont entre les paradigmes.** L'ontologie n'est pas un artéfact accessoire : c'est elle qui donne aux contraintes (Z3, OR-Tools) et au modèle probabiliste (Pyro) un vocabulaire commun. Sans représentation explicite du domaine, les solveurs ne savent pas sur quoi raisonner.

### Prochaines étapes

- **Consolider les fondations** : chaque paradigme mobilisé ici possède sa série dédiée. Si l'une des couches vous a paru opaque, c'est le signal pour la reprendre à la source — [Search](../Search/README.md) (A*, CSP, CP-SAT), [SymbolicAI](../SymbolicAI/README.md) (ontologies, Z3, Tweety), [Probas](../Probas/README.md) (Infer.NET, PyMC, Pyro), [ML](../ML/README.md) (régression logistique, explicabilité). Le capstone révèle souvent les fondamentaux à approfondir.
- **Pousser vers les extensions** : la section [Pour aller plus loin](#extensions-possibles) esquisse les directions de recherche naturelles — reformuler OncoPlan en MDP ([RL](../ML/ApprentissageParRenforcement/README.md)), boucler un LLM pour générer des hypothèses validées par Z3, faire délibérer plusieurs agents ([GameTheory](../GameTheory/README.md)). Chacune transforme l'une des couches en un composant appris ou distribué.
- **Transposer le pattern** : l'architecture « jumeau + contraintes + incertitude + optimisation » n'est pas propre au médical. Projeter les cinq couches sur un autre domaine (logistique, énergie, finance) est le meilleur moyen de vérifier que la compétence acquise est la *composition*, pas la recette clinique.

### Le fil rouge

Au-delà des techniques, la leçon transversale est une **discipline de l'architecture** : savoir reconnaître, face à un problème réel, quelle partie relève d'une contrainte dure (à déléguer à un solveur), quelle partie d'une incertitude irréductible (à confier à un modèle probabiliste), quelle partie d'une optimisation (à résoudre par recherche ou apprentissage) — et surtout, dans quel *ordre* les composer. Cette compétence de décomposition et de composition n'appartient à aucune série prise isolément ; c'est précisément ce qu'une étude de cas interdisciplinaire cherche à forger, et ce qui distingue un praticien capable de confronter un problème métier réel d'un spécialiste d'un seul paradigme.

## FAQ

### Faut-il avoir suivi toutes les séries avant de commencer les études de cas ?

Non, mais les prérequis varient par projet. Le **Diagnostic Médical** nécessite d'avoir vu Search Part 1 (recherche informée) et Search Part 2 (CSP/Z3). L'**Oncology Planning** nécessite Probas (inférence bayésienne) et idéalement Planners (CP-SAT). Le **SmartGrid Energy** nécessite Planners (CP-SAT / OR-Tools) et Probas (inférence bayésienne du risque de panne). L'**Audit d'algorithme** n'exige qu'un modèle supervisé déjà entraîné et pandas. Chaque projet indique les prérequis spécifiques dans sa section. Commencez par le projet dont vous maîtrisez les prérequis.

### Qu'est-ce qu'un jumeau numérique patient ?

Un **jumeau numérique** est un modèle computationnel qui simule le comportement d'un patient virtuel face à un traitement. Dans OncoPlan, le modèle probabiliste (Pyro) estime la réponse tumorale en fonction des paramètres patient (âge, stade, biomarqueurs) et du protocole proposé. Le jumeau permet de tester des scénarios de traitement sans risque pour le patient réel.

### Les données médicales sont-elles réelles ?

Les notebooks utilisent des **données synthétiques** (générées pour être pédagogiquement réalistes) ou des **données publiques anonymisées** (quand disponibles). Aucune donnée patient réelle n'est incluse. Les modèles sont simplifiés pour rester compréhensible — un modèle clinique réel aurait des dizaines de variables supplémentaires.

### Quels packages Python sont nécessaires ?

`pip install -r requirements.txt` installe tout : numpy, pandas, matplotlib, seaborn, z3-solver, pyro-ppl, ortools, scikit-learn, shap, lime. Aucune dépendance externe (API, Docker, GPU) n'est requise.

### Quelle est la différence entre diagnostic médical et planification oncologique ?

Le **Diagnostic Médical** résout un problème de classification : étant donné des symptômes, identifier la maladie (recherche dans un espace d'états + contraintes Z3). L'**Oncology Planning** résout un problème d'optimisation : étant donné un diagnostic, planifier le meilleur protocole de traitement sous contraintes de toxicité et délais (CP-SAT + modèle probabiliste). Ce sont deux paradigmes distincts couverts par des séries différentes.

### Quelle est la différence entre le template étudiant et la solution ?

Le template étudiant (`student/`) contient le squelette du projet : classes avec méthodes `pass` ou `return None` (`# TODO étudiant`), structures de données pré-remplies, et tests unitaires pour valider chaque composant. La solution (`solution/`) implémente chaque méthode complètement. La pédagogie recommande un parcours en 3 phases : (1) comprendre la solution de référence, (2) implémenter le template en s'appuyant sur les tests, (3) étendre avec des variantes personnelles. Le template est exécutable end-to-end grâce aux stubs conformes (pas de `raise NotImplementedError`). L'**Audit d'algorithme** suit une forme plus légère : son carnet étudiant porte le dossier complet et ne laisse en stub que ses trois exercices, à confronter au corrigé type.

## Études de cas et paradigmes

| Sous-projet | Parcours | Paradigmes mobilisés |
|-------------|----------|----------------------|
| [Diagnostic médical](Diagnostic-Medical/) | étudiant et solution | A* + génétique + Z3 (CSP) |
| [Planification en oncologie](Planification-Oncologie/) | étudiant et solution | Ontologie + CSP/OR-Tools + Pyro probabiliste + bonus smart contract (`OncoContract`) |
| [Réseau électrique intelligent](Reseau-Electrique-Intelligent/) | étudiant et solution | CP-SAT + modélisation bayésienne du risque de défaillance + optimisation multi-objectif (coût/CO2) |
| [Audit d'algorithme](Audit-Algorithme/) | étudiant et solution | Régression logistique (scikit-learn) + équité par sous-groupe + SHAP + LIME + contrefactuel + verdict |

Ces projets associent symbolique (CSP et ontologie), statistique (probabilités et évolution), recherche, optimisation et, pour l'audit, apprentissage supervisé et explicabilité.

Chaque notebook solution fait l'objet d'une **validation par assertions** (cellule terminale `tests_automatises()` ou prints discriminants) dans son sous-dossier `solution/` ; le template `student/` porte les stubs conformes (règle C.1 : `pass` / `return None` / `print("Exercice à compléter")` / jamais `raise NotImplementedError`) et reste exécutable end-to-end. La cohérence est garantie par `requirements.txt` au racine (`numpy`, `pandas`, `matplotlib`, `seaborn`, `z3-solver`, `rdflib`, `pyro-ppl`, `torch`, `ortools` — 9 dépendances communes aux trois premiers cas, auxquelles s'ajoutent `scikit-learn`, `shap` et `lime` pour l'audit).

## Écosystème MCP et parenté cross-lane

Cette série est un **point de convergence** des autres séries du dépôt : chaque étude de cas mobilise les couches atomiques du cursus. Le tableau ci-dessous fait la cartographie explicite des paradigmes atomiques combinés :

| Étude de cas | [Search](../Search/README.md) | [Sudoku](../Sudoku/README.md) | [SymbolicAI](../SymbolicAI/README.md) | [Probas](../Probas/README.md) | [ML](../ML/README.md) |
|---|---|---|---|---|---|
| Diagnostic-Medical-Python | A* (`Part1-Foundations`) | Génétique ([`Sudoku-03-Genetic-Python`](../Sudoku/Sudoku-03-Genetic-Python.ipynb)) | — | — | — |
| Planification-Oncologie-Python | CSP / CP-SAT (`Part2-CSP`) | — | Ontologie OWL ([SemanticWeb](../SymbolicAI/SemanticWeb/README.md)) | Bayésien / Pyro | — |
| Reseau-Electrique-Intelligent | CP-SAT / OR-Tools (`Part2-CSP`) | — | — | Bayésien (risque) | — |
| Audit-Algorithme-Python | — | — | — | — | Régression logistique (scikit-learn), SHAP, LIME |

Trois familles d'**outils d'infrastructure** MCP rendent les projets interopérables :

1. **MCP Jupyter** (`mcp__jupyter-papermill__*`) — exécution kernelisée des notebooks. Note bug #835 : ne doit **jamais** être appelé naïvement ; re-exécution = `nbconvert --execute` Bash `timeout`-wrap.
2. **MCP QC Cloud** (`mcp__qc-mcp-lite__*`) — backtest cloud pour notebooks QuantConnect. Les CaseStudies n'en dépendent pas directement, mais le pipeline QC illustre la même discipline de composition (contraintes + incertitude + optimisation) dans un autre domaine.
3. **Validation pre-commit** (`.pre-commit-config.yaml`) — gitleaks + notebook validator (règle C.2 : outputs cohérents) bloquent les PRs qui dégraderaient les contrats inter-séries.

**Parenté cross-lane** : CaseStudies ne maintient pas un dépôt isolé, mais sert de **hub d'intégration** pour ~8 séries atomiques. Toute évolution d'une série fondamentale (nouvelle méthode de recherche dans Search, nouveau solveur dans Probas, nouveau moteur dans SymbolicAI) enrichit potentiellement les projets CaseStudies — c'est l'**effet de composition** qui justifie le découpage en couches plutôt qu'en silos.

---

*Version 1.5.0 — Décembre 2026 — quatrième étude de cas, Audit d'algorithme (#28136) : parcours à quatre, prérequis et dépendances du cas, table des paradigmes et cartographie complétées.*

*Version 1.4.0 — Novembre 2026 — mise à la forme cible des grands README (#3973) : section « Comment lire ce README », parcours principal numéroté avec la colonne « Ce qu'on y apprend », section « Approfondissements » portant les exercices d'extension des trois fiches projet (#25509).*

*Version 1.3.0 — Juillet 2026 — audit §E whole-file gate (réconciliation disque↔catalogue 6 nb + correction 5 incohérences prose : 3 paradigmes / validation par assertions / requirements.txt 9 deps / Sudoku-03 référence génétique / `SVI+Trace_ELBO` au lieu de `poutine.scale` / tree structure avec README.md+subject.md par cas). EPIC #3975 tranche casestudies.*
