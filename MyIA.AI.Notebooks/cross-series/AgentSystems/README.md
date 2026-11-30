# AgentSystems — systèmes d'agents composables

**Projet cross-séries.** La boucle d'un agent — *percevoir → décider → agir* — est
une **méthode d'orchestration** qui mobilise à la fois la perception (GenAI/ML),
le raisonnement symbolique (une spine composable, la valeur d'information comme
critère de décision), la recherche (la boucle de décision) et la compression (le
rejeu d'une politique amortie). Ce projet la démontre sur un ou plusieurs
carnets, chacun isolant une capacité de la boucle.

## Comment lire ce README

Le principe [« Choisir sa vitesse de lecture »](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture) distingue le parcours principal, les approfondissements et les prolongements de recherche.

- **Vous découvrez** : prenez les carnets dans l'ordre. Le premier isole la **spine composable** — la boucle *percevoir → représenter → inférer → décider → vérifier → exécuter → observer* comme squelette réutilisable ; le second isole la **perception active**, qui ne lit que les capteurs dont la valeur d'information vaut le coût de l'observation.
- **Vous creusez une pièce** : chaque carnet est un squelette où les pièces sont interchangeables derrière des interfaces, et la section « Approfondissements » dit ce que cette interchangeabilité permet de mesurer.
- **Vous cherchez la recherche en cours** : la section « La thèse transversale » situe le projet — une méthode d'orchestration, pas une application de domaine — et la section « Jumeaux Rust » nomme le registre de conformité différentielle qui compare les portages à la référence Python.

## Carnets

| Carnet | Ce qu'on y apprend (capacité isolée) | Séries mobilisées |
|--------|-----------------|-------------------|
| [AgentSystems-01 — Perception → Action](AgentSystems-01-Perception-Vers-Action-Python.ipynb) · [jumeau C#](AgentSystems-01-Perception-Vers-Action-CSharp.ipynb) | La **spine composable** : la boucle *percevoir → représenter → inférer → décider → vérifier → exécuter → observer* comme *squelette réutilisable*, l'inférence (déterministe **ou** LLM) comme *point de composition*. | Search, SymbolicAI, Compression, GenAI |
| [AgentSystems-02 — Perception active et valeur d'information](AgentSystems-02-Perception-Active-Valeur-Information-Python.ipynb) · [jumeau C#](AgentSystems-02-Perception-Active-Valeur-Information-CSharp.ipynb) · [jumeau Rust](AgentSystems-02-Perception-Active-Valeur-Information-Rust.ipynb) | La **perception active** : ne lire que les capteurs dont la **valeur d'information** (EVOI, baisse du risque bayésien qu'elle rend possible) vaut le coût de l'observation — la politique *observer ce qui compte* opposée à *lire tout*, avec sondage Monte-Carlo du postérieur et politique d'arrêt. | Autoportant (théorie de la décision) |

Le deuxième angle du projet — la **perception active** (ne lire que les capteurs
dont la **valeur d'information** justifie le coût) — est porté par
**AgentSystems-02**, en trois versions : une version Python (référence), un
jumeau C# et un portage Rust (`std` seul, sorties comparées à la référence par
le registre de conformité).

## Approfondissements — ce que la composition permet de mesurer

Le projet n'a **aucun palier lettré** : ses carnets sont les étapes du parcours principal, et l'approfondissement vit dans ce que chaque étape rend visible. Trois voies le portent.

- **La pièce interchangeable.** La boucle ne dépend pas de son cerveau : l'inférence déterministe et l'inférence LLM se substituent derrière la même interface, et ce qui change se mesure — le coût d'inférence — tandis que la vérification et la safety bound, elles, ne changent pas.
- **Le critère de décision.** AgentSystems-02 fait de la **valeur d'information** le critère d'observation : ne lire que les capteurs dont la baisse du risque bayésien qu'ils rendent possible vaut leur coût, avec sondage Monte-Carlo du postérieur et politique d'arrêt. C'est de la théorie de la décision, sans dépendance à une autre série.
- **Le portage vérifié.** Les jumeaux C# et Rust rejouent les mêmes carnets, et le registre de conformité différentielle compare leurs sorties à la référence Python : l'approfondissement d'un portage n'est pas la traduction, c'est la comparaison.

## La thèse transversale

Un **agent composable** n'est ni un LLM ni un classifieur : c'est un **squelette**
qu'on assemble avec des *pièces* interchangeables derrière des interfaces. La même
boucle tourne avec un cerveau déterministe ou un LLM ; la vérification et la
safety bound ne changent pas, seul le **coût d'inférence** change. Et comme tout
actif amorti (cf. [`Compression-07b`](../../InformationCalcul/Compression/Compression-07b-Triage-LLM-Semantic-Kernel-Python.ipynb)),
la politique découverte une fois se **rejoue à coût nul**.

> **Position du projet.** C'est une **méthode transversale**, pas une application
> de domaine : elle ne résout pas un problème métier, elle montre comment
> **combiner** des concepts déjà vus dans plusieurs séries pour construire un
> système d'agents. C'est ce qui le distingue des [case studies](../../CaseStudies/)
> (domaine-ancrées) et des projets [`matching-cv`](../matching-cv/) /
> [`socle-metadata-driven`](../socle-metadata-driven/) de ce répertoire.

## Jumeaux Rust

Les **portages Rust** de la série — bibliothèque `std` seule, sans crate, sans
réseau — dont les sorties sont comparées à la référence Python par le registre
de conformité différentielle (`scripts/notebook_tools/rust_conformance.d/`) :

- [AgentSystems-01 — Perception → Action (Rust)](AgentSystems-01-Perception-Vers-Action-Rust.ipynb)
