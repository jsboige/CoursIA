# Projets cross-séries

[↑ Tous les notebooks](../README.md)

Ce répertoire rassemble des **projets transversaux** qui mobilisent simultanément plusieurs séries pédagogiques du cursus (Search, GameTheory, GenAI, ML, SymbolicAI, Probas…). Là où chaque série enseigne *une* famille de techniques, un projet cross-séries montre comment **les combiner** sur une application concrète de bout en bout.

Les séries du cours isolent volontairement les concepts pour les rendre enseignables : on apprend la recherche dans `Search/`, l'appariement et les jeux dans `GameTheory/`, les embeddings et le RAG dans `GenAI/`, le matching supervisé dans `ML/`. Mais une application réelle ne respecte pas ces frontières — elle assemble ce qui marche, d'où qu'il vienne.

Ces projets servent donc d'**exemples-capstones** : chacun est autonome (son propre README, ses dépendances, ses tests) et illustre une **intégration multi-domaines** que les notebooks mono-série ne peuvent pas montrer seuls. L'objectif n'est pas d'introduire de nouveaux concepts, mais de **rejouer plusieurs concepts déjà vus** dans un même système, et de comparer leurs comportements sur un problème commun.

## Comment lire ce README

Le principe [« Choisir sa vitesse de lecture »](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture) s'applique ici comme partout dans le cursus.

- **Vous cherchez un projet à explorer** : la table ci-dessous dit ce que chaque projet mobilise et où il commence ; chaque dossier a son propre README, qui reprend le détail (objectifs, parcours, installation).
- **Vous voulez comprendre ce qu'un projet cross-séries apporte de plus** : la section « Approfondissements » développe la leçon transversale de chaque projet — le contraste entre approches, ce qu'un socle partagé évite de réécrire, ce que la forme d'un effet commande à son réglage.
- **Vous venez exécuter** : la section « Prérequis et installation » dit quel environnement chaque projet exige (Python seul, .NET avec le socle construit, ou modèle local servi).

## Parcours principal

Chaque projet a son propre parcours détaillé dans son README ; la table ci-dessous est le point d'entrée du dossier — un carnet par ligne, numéros nus.

### [AgentSystems](AgentSystems/README.md) — systèmes d'agents composables

| # | Notebook | Ce qu'on y apprend | Prérequis |
| --- | --- | --- | --- |
| 01 | [Perception → Action](AgentSystems/AgentSystems-01-Perception-Vers-Action-Python.ipynb) · [jumeau C#](AgentSystems/AgentSystems-01-Perception-Vers-Action-CSharp.ipynb) · [portage Rust](AgentSystems/AgentSystems-01-Perception-Vers-Action-Rust.ipynb) | La boucle percevoir → représenter → inférer → décider → vérifier → exécuter → observer comme squelette réutilisable, l'inférence isolée derrière une interface, un invariant de couverture qui rejette tout plan incomplet avant exécution, une safety bound qui arrête une découverte divergente. | Python ; le jumeau C# et le portage Rust reprennent le même plan. |
| 02 | [Perception active et valeur d'information](AgentSystems/AgentSystems-02-Perception-Active-Valeur-Information-Python.ipynb) · [jumeau C#](AgentSystems/AgentSystems-02-Perception-Active-Valeur-Information-CSharp.ipynb) · [portage Rust](AgentSystems/AgentSystems-02-Perception-Active-Valeur-Information-Rust.ipynb) | La valeur d'information d'un capteur calculée comme baisse du risque bayésien, le critère « valeur nette positive », et la boucle qui s'arrête dès qu'aucune observation ne vaut son coût. | Python ; après le carnet 01. |
| 02b | [Perception active à deux étapes](AgentSystems/AgentSystems-02b-Perception-Active-Deux-Etapes-Python.ipynb) | Une règle myope face à une politique qui prévoit de pouvoir acheter une seconde lecture, comparées sur toutes les branches. | Python seul ; le 02. |
| 03 | [Trois cerveaux sur le même banc](AgentSystems/AgentSystems-03-Trois-Cerveaux-Meme-Banc-Python.ipynb) | Un même banc et un même catalogue pour des cerveaux interchangeables derrière l'interface `Cerveau` — règle déterministe, cascade hybride, cerveau LLM invoqué pour de vrai — et le verdict qui nomme le gagnant et son coût. | Python ; un modèle local servi (voir le README du projet). |
| 04 | [Un modèle, trois harnais](AgentSystems/AgentSystems-04-Un-Modele-Trois-Harnais-Python.ipynb) | Les mêmes tâches et la même graine sous des enveloppes différentes — sans enveloppe, harnais Semantic Kernel, boucle écrite à la main — ce que l'enveloppe fait réussir, ce qu'elle coûte, et les sondes qui bornent ce qu'elle ne corrige pas. | Python ; un modèle servi par Ollama ou une API compatible OpenAI. |
| 05 | [Reprise et révision d'une décision rejouée](AgentSystems/AgentSystems-05-Reprise-Revision-Decision-Rejouee-Python.ipynb) | Une recette apprise hier ne convient plus aujourd'hui : la constater par un aller-retour, réviser la croyance, puis réparer le plan ou déclarer l'impossibilité, face à une mémoire qui ne retire rien et à une remise à zéro. | Python et `matplotlib` ; le 01. |
| 06 | [Trois agents, une seule source](AgentSystems/AgentSystems-06-Accord-Sources-Python.ipynb) | Distinguer accord sur un cache commun et observations indépendantes ; chiffrer contrôle et abstention. | Python 3.10+ ; probabilités élémentaires. |

### [socle-metadata-driven](socle-metadata-driven/) — le socle .NET démontré

| # | Notebook | Ce qu'on y apprend | Prérequis |
| --- | --- | --- | --- |
| 02 | [Socle métadonnées-driven](socle-metadata-driven/Socle-02-MetadataDriven-CSharp.ipynb) | Le socle transverse `MyIA.AI.Shared` démontré sur un domaine factice : découverte par décoration, sérialisation round-trip JSON et XML, prédicat métier low-code compilé depuis une chaîne. | .NET 9 et la DLL du socle construite (voir le README du carnet). |
| 01 | [L'Explorer pattern](socle-metadata-driven/Socle-01-ExplorerPattern-CSharp.ipynb) | Le versant édition du même socle : une surface d'édition pilotée par les attributs du domaine plutôt que par du code d'interface. Se lit après le carnet précédent, dont il reprend les primitives. | .NET 9 et la DLL du socle construite. |

### [Evaluation-Livraison](Evaluation-Livraison/README.md) — mesurer avant de livrer

| # | Notebook | Ce qu'on y apprend | Prérequis |
| --- | --- | --- | --- |
| 01 | [Protocole d'évaluation reproductible](Evaluation-Livraison/Evaluation-Livraison-01-Protocole-Python.ipynb) | Jouer un protocole d'évaluation complet sur un cas réel du dépôt : route déclarée, référence épinglée par empreinte, juge déterministe auto-testé, seuils écrits avant la mesure, verdict affiché seuil par seuil. | Python ; le modèle local du siège (voir le README du projet). |

### [NotionsInteractives](NotionsInteractives/README.md) — un paramètre, un effet

| # | Notebook | Ce qu'on y apprend | Prérequis |
| --- | --- | --- | --- |
| 01 | [Atelier de notions interactives](NotionsInteractives/NotionsInteractives-01-Atelier-Python.ipynb) | Des notions-clés du cursus, chacune réduite à un paramètre unique : un curseur, une figure committée à plusieurs valeurs, une lecture du résultat — et le classement des effets en monotones, à optimum, à seuil. | Python ; les widgets s'exécutent localement, la figure reste lisible sur GitHub. |

Les projets sans carnet — [matching-cv](matching-cv/), une application web Flask, et [qcm](qcm/), la banque de questions partagée — se parcourent par leur [README](matching-cv/README.md) [respectif](qcm/README.md) et leurs documents dédiés.

## Approfondissements

### matching-cv : plusieurs lectures d'un même problème

Le projet [`matching-cv/`](matching-cv/README.md) prend un problème unique — apparier des CV de consultants à des fiches de poste — et le résout par des approches concurrentes, chacune ancrée dans une série différente :

| Approche | Principe | Série d'origine |
|----------|----------|-----------------|
| **Simple (mots-clés)** | Comptage des mots-clés partagés entre CV et offre — une baseline transparente. | **ML** / `Search` (matching par recherche lexicale, baseline de classification) |
| **Sémantique (meilleur score)** | Embeddings OpenAI `text-embedding-3-small` (via Semantic Kernel), similarité cosinus, cache vectoriel ChromaDB. | **GenAI** (embeddings, vector store) |
| **Sémantique (stable)** | Appariement *stable* par l'algorithme de Gale-Shapley (variante Hospital-Resident) sur les scores sémantiques. | **GameTheory** (appariement stable ; cf. `GameTheory/` et `GameTheory/SocialChoice/social_choice_core_lean/SocialChoice/`) |

La leçon transversale est que **le « meilleur » appariement dépend du critère** : le meilleur score individuel n'est pas le même que l'appariement globalement stable au sens de Gale-Shapley, où aucune paire candidat/poste n'a intérêt à se ré-apparier. Comparer les approches sur les mêmes données rend visible la différence entre *optimisation locale* et *stabilité globale*.

> **Note pédagogique.** `matching-cv` a été produit sous orchestration automatisée comme extension d'un atelier élémentaire ; sa trace d'orchestration n'a pas été conservée. Sa valeur tient à l'**illustration** de l'intégration cross-séries plus qu'à un déroulé pas-à-pas — voir son [README dédié](matching-cv/README.md) et son [introduction](matching-cv/docs/INTRODUCTION.md) pour le détail, et l'[audit d'équité](matching-cv/docs/FAIRNESS.md) pour ce que chaque approche retient par sous-groupe.

### socle-metadata-driven : le socle partagé démontré

À l'inverse de `matching-cv` qui **combine** plusieurs séries sur une même application, [`socle-metadata-driven/`](socle-metadata-driven/Socle-02-MetadataDriven-CSharp.ipynb) illustre ce qui est **partagé** par toutes les familles .NET du cursus : le socle transverse [`MyIA.AI.Shared`](../../dotnet/MyIA.AI.Shared/). Ce socle factorise des besoins transverses — découverte, persistance, logique déclarative — qu'autrement chaque série ré-écrirait. Le carnet les met en scène sur un domaine factice (facturation / catalogue) en des moments successifs :

| Moment | Principe démontré | API du socle |
|--------|-------------------|--------------|
| **Décoration → introspection** | Des attributs (`[MainCategory]`, `[AttributeContainer]`) rendent les types découvrables *sans aucun appel d'enregistrement* ; un conteneur de réflexion les groupe par catégorie et par rôle. | `ReflectedProviderContainer.FromAssembly<T>()` |
| **Sérialisation round-trip** | Le même graphe d'entités (hiérarchie `IChildEntity` multi-niveaux) part et revient intact en JSON **et** en XML, référence parent re-liée. | `MetadataJsonSerializer`, `MetadataXmlSerializer` |
| **Prédicat universel métier (Flee)** | Une règle métier est une **chaîne** — venue d'un fichier, d'un CSV, d'un utilisateur non-développeur — compilée une fois puis appliquée à N instances. C'est la différence entre coder des branches `if` et piloter la logique métier par les données. | `FleePredicateBuilder.Create<T>(regle)` |

La leçon transversale est qu'un **socle** fait basculer ce qui était ré-écrit dans chaque projet (comment découvre-t-on mes types ? comment persiste-t-on ma configuration ? où vit ma règle métier ?) vers une **convention partagée et testée une fois pour toutes**. Le carnet inclut des exercices stub (enregistrement explicite, sérialisation d'une hiérarchie personnalisée, règle à seuil variable) qui déclinent chacun des moments. Le compilateur de règles vit dans [`FleePredicateBuilder`](../../dotnet/MyIA.AI.Shared/ComponentModel/Rules/FleePredicateBuilder.cs), et le carnet [Explorer pattern](socle-metadata-driven/Socle-01-ExplorerPattern-CSharp.ipynb) montre le versant édition du même socle : une surface d'édition pilotée par les attributs du domaine.

### NotionsInteractives : un paramètre, plusieurs formes d'effet

Le projet [`NotionsInteractives/`](NotionsInteractives/NotionsInteractives-01-Atelier-Python.ipynb) prend le problème inverse des précédents : il ne combine pas des séries dans une application, il **juxtapose des notions** prises dans plusieurs séries pour rendre visible ce qu'elles ont en commun — **un seul paramètre décide, et l'effet est lisible sur une figure**.

| Forme d'effet | Notions | Ce qu'elle demande à qui règle le paramètre |
|---------------|---------|---------------------------------------------|
| **Monotone** | Température d'échantillonnage, top-p, mise à jour Beta, température du recuit | Savoir dans quel sens ça va, et à quelle vitesse |
| **À optimum** | Pas d'apprentissage, seuil de décision, largeur de proposition MCMC, epsilon-greedy | Trouver une valeur intermédiaire — c'est là qu'est le travail |
| **À seuil** | Tentation du dilemme du prisonnier, ratio clauses/variables en 3-SAT | Localiser la bascule, puis savoir qu'elle n'est franche qu'à la limite |

Chaque notion occupe le même plan : l'enjeu, une figure statique à plusieurs valeurs du paramètre — committée avec le carnet, parce que GitHub et le site n'exécutent pas les widgets —, une « Lecture du résultat » où les valeurs citées sont celles de sa propre figure, puis le widget qui rejoue l'expérience en direct.

La leçon transversale est que **la nature de l'effet commande la méthode de réglage** : chercher un optimum là où la relation est monotone, ou pousser une valeur monotone jusqu'à ce que quelque chose casse, sont les deux erreurs que ce classement évite. Le cas 3-SAT est traité honnêtement : à taille finie, la transition est une pente étalée, et non la marche verticale que décrit la limite thermodynamique — le carnet nomme les deux.

### qcm et Evaluation-Livraison : la donnée partagée, puis sa mesure

La banque [`qcm/`](qcm/README.md) n'est pas un projet-capstone mais l'**actif de données transverse** : des questions à choix multiple converties des exports XML Moodle historiques, publiées par thème en YAML, et consommées par le dispositif d'auto-évaluation des notebooks. Le projet [`Evaluation-Livraison/`](Evaluation-Livraison/README.md) en est le pendant de mesure : un protocole d'évaluation reproductible rejoué sur cette banque publiée — route déclarée, juge déterministe, seuils écrits avant la mesure, verdict affiché seuil par seuil. Ensemble, ils ferment la boucle qu'un projet cross-séries illustre : **la référence existe déjà, la mesure peut être vérifiée**.

## Sous-séries

- [AgentSystems/](AgentSystems/README.md) — systèmes d'agents composables : la boucle perception → action comme squelette, l'inférence comme point de composition, la perception active par valeur d'information. Carnets Python avec jumeaux C# et portages Rust.
- [Evaluation-Livraison/](Evaluation-Livraison/README.md) — protocole d'évaluation reproductible sur la banque de questions publiée.
- [NotionsInteractives/](NotionsInteractives/README.md) — atelier à widgets : des notions-clés du cursus, chacune réduite à un paramètre unique.
- [matching-cv/](matching-cv/README.md) — application web Flask comparant des algorithmes d'appariement CV ↔ fiche de poste.
- [qcm/](qcm/README.md) — banque de questions QCM convertie des banques Moodle historiques, consommée par l'auto-évaluation.
- [socle-metadata-driven/](socle-metadata-driven/) — carnets .NET démontrant le socle transverse `MyIA.AI.Shared`.

Autres fichiers du dossier : [i18n/](i18n/) porte le CSV de traduction de ce README et la copie de travail anglaise (Epic #1650).

## Prérequis et installation

### Python (matching-cv, NotionsInteractives, Evaluation-Livraison, AgentSystems)

Un environnement virtuel Python 3.10 ou plus suffit pour les carnets Python. `matching-cv` a ses propres dépendances (`requirements.txt`, scripts d'installation fournis pour Windows et macOS/Linux) ; les carnets `Evaluation-Livraison` et `AgentSystems` 03-04 exigent en outre l'accès au modèle local du siège — adresse et clé lues dans l'environnement, jamais écrites dans les carnets.

### .NET 9 (socle-metadata-driven, jumeaux C#)

Les carnets .NET exigent .NET 9 et .NET Interactive, et la DLL du socle `MyIA.AI.Shared` construite au préalable — chaque carnet du projet ouvre par la procédure exacte.

### Rust (portages)

Les portages Rust d'AgentSystems se lisent comme jumeaux des carnets Python ; leur exécution exige la chaîne Rust et le dépôt des portages.

### En cas de souci

Le [README du dépôt](../../README.md#prérequis) décrit l'installation générale du cursus (Python, Conda, .NET Interactive) ; le [README du hub](../README.md) dit où chaque famille vit.

## Pour aller plus loin

- Les séries mobilisées ont chacune un README qui développe les concepts rejoués ici : [`Search/`](../Search/README.md), [`GameTheory/`](../GameTheory/README.md), [`GenAI/`](../GenAI/README.md), [`ML/`](../ML/README.md), [`Probas/`](../Probas/README.md).
- Le socle .NET transversal se lit à la source : [`MyIA.AI.Shared`](../../dotnet/MyIA.AI.Shared/).
- Pour la partie mesure, le protocole d'`Evaluation-Livraison` se confronte aux seuils qu'il déclare : [README du projet](Evaluation-Livraison/README.md).

## Ressources

- [Introduction de matching-cv](matching-cv/docs/INTRODUCTION.md) et [audit d'équité](matching-cv/docs/FAIRNESS.md) — le détail du projet Flask et ce que chaque approche retient par sous-groupe.
- [Format de la banque QCM](qcm/README.md) — la structure YAML des questions et les thèmes publiés.
- Le socle [Flee](https://github.com/mpennington/Flee) (expression evaluator .NET) utilisé par le prédicat low-code.

---

*Version anglaise d'origine préservée : [README.en.md](README.en.md) (Epic #1650, Phase 0.5).*
