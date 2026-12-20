# AgentSystems — systèmes d'agents composables

[↑ Projets cross-séries](../README.md) · [Tous les notebooks](../../README.md)

Un agent, ici, n'est ni un LLM ni un classifieur : c'est un **squelette** que l'on assemble
avec des pièces interchangeables derrière des interfaces. La boucle
*percevoir → représenter → inférer → décider → vérifier → exécuter → observer* tourne avec un
cerveau déterministe ou avec un autre, sans que ses garde-fous changent. La perception
elle-même devient ensuite un choix, puisqu'une observation ne vaut son prix que si elle peut
changer la décision. Chaque carnet isole une capacité de cette boucle.

## Objectifs d'apprentissage

À l'issue de la série, vous serez capable de :

1. **Lire** la boucle perception → action comme un squelette réutilisable, et non comme un
   script.
2. **Traiter l'inférence comme un point de composition** : le même agent tourne avec un
   cerveau déterministe ou avec un second branché au même endroit ; seul le coût d'inférence
   change.
3. **Composer avec des garde-fous** : la vérification de complétude rejette un plan incomplet
   avant exécution, et la safety bound arrête une découverte divergente.
4. **Mesurer l'amortissement** d'une politique découverte une fois, puis rejouée sans nouvelle
   inférence.
5. **Calculer la valeur d'information** d'un capteur — la baisse du risque bayésien qu'il rend
   possible, moyennée sur ses lectures — et n'acheter que les observations de valeur nette
   positive.

## Comment lire ce README — Découverte

Le principe [« Choisir sa vitesse de lecture »](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture)
permet de choisir sa profondeur de lecture.

- **Vous découvrez** : suivez les numéros dans l'ordre. Le 01 pose la boucle, son point de
  composition et ses garde-fous ; le 02 reprend cette boucle et y ajoute le choix de ce qu'on
  observe.
- **Vous préférez C# ou Rust** : les carnets 01 et 02 ont un jumeau dans chaque langue, sur le
  même plan ; la section « Jumeaux C# et Rust » dit ce qu'ils reprennent et ce qu'ils
  approchent.
- **Vous creusez** : les exercices de fin de carnet, puis la section « Approfondissements »,
  mènent à la composition d'un second système sur les mêmes primitives.

## Parcours principal — Découverte

| # | Notebook | Ce qu'on y apprend | Public | Pour approfondir |
| --- | --- | --- | --- | --- |
| 01 | [Perception → Action](AgentSystems-01-Perception-Vers-Action-Python.ipynb) · [jumeau C#](AgentSystems-01-Perception-Vers-Action-CSharp.ipynb) · [portage Rust](AgentSystems-01-Perception-Vers-Action-Rust.ipynb) | La perception ramenée à une représentation commune, l'inférence isolée derrière une interface, un invariant de couverture qui rejette tout plan incomplet avant exécution, une safety bound qui arrête une découverte divergente, puis le rejeu d'une politique découverte sans nouvelle consultation du cerveau. | Découverte ; Python 3.10 ou plus et la programmation orientée objet (classes, polymorphisme). Durée annoncée par le carnet : environ 1 h 30. | Les exercices du carnet : étendre la perception, écrire une opération inversible, brancher un autre point de composition. |
| 02 | [Perception active et valeur d'information](AgentSystems-02-Perception-Active-Valeur-Information-Python.ipynb) · [jumeau C#](AgentSystems-02-Perception-Active-Valeur-Information-CSharp.ipynb) · [portage Rust](AgentSystems-02-Perception-Active-Valeur-Information-Rust.ipynb) | La valeur d'information d'un capteur calculée comme baisse du risque bayésien, le critère `EVOI > coût`, et la boucle qui s'arrête dès qu'aucune observation n'a de valeur nette positive — la politique *observer ce qui compte* opposée à *lire tous les capteurs*. | Découverte ; après le carnet 01. | Les exercices du carnet et la bibliographie qu'il cite. |
| 03 | [Trois cerveaux sur le même banc](AgentSystems-03-Trois-Cerveaux-Meme-Banc-Python.ipynb) | Un même banc, un même corpus et un même catalogue pour trois cerveaux derrière l'interface `Cerveau` — règle déterministe, cascade hybride, cerveau LLM de Compression-07b invoqué pour de vrai : quatre nombres par cerveau (coût total, appels au modèle, taux de rejeu, couverture) et le verdict qui nomme le gagnant et son coût. | Découverte ; après le carnet 01. Le cerveau LLM exige `semantic-kernel`, `openai` et l'endpoint vLLM configuré dans le fichier GenAI `.env`. Durée annoncée par le carnet : environ 2 h. | Les exercices du carnet : clé de catalogue plus fine, routage par forme. |
| 04 | [Un modèle, trois harnais](AgentSystems-04-Un-Modele-Trois-Harnais-Python.ipynb) | Quatre conditions sur le même banc, avec le même modèle, les mêmes tâches et la même graine : sans enveloppe, harnais minimal Semantic Kernel, boucle écrite à la main (relance, reprise, clôture de budget, réparation), plan-exécution-inspection-réécriture. Ce que l'enveloppe fait réussir, ce qu'elle coûte en jetons, et deux sondes qui bornent ce qu'elle ne corrige pas. | Découverte ; après le carnet 01 ; un modèle servi par Ollama ou une API compatible OpenAI. Durée annoncée par le carnet : environ 1 h 30. | Les trois exercices : lire les divergences entre harnais, ajouter une calculatrice au harnais écrit, mesurer la stabilité d'un verdict sur plusieurs graines. |

## Jumeaux C# et Rust

Les carnets 01 et 02 existent en Python, en C# et en Rust. Les carnets 03 et 04 sont
pour l'instant disponibles en Python seulement ; le carnet 04 interroge un modèle servi par
Ollama ou une API compatible. Les jumeaux suivent le même plan et portent
les mêmes exercices ; le portage Rust du carnet 01 ajoute une section « Ce qui change en
Rust ». Les portages Rust n'utilisent que la bibliothèque standard du langage.

Le carnet 03 n'a pas encore de jumeau C# ni Rust : il appelle l'endpoint vLLM configuré via le
harnais Semantic Kernel de Compression-07b (Python), et son jumeau viendra quand un harnais
équivalent existera dans ces langues.

Leurs sorties sont comparées à la référence Python par le registre de conformité
différentielle (`scripts/notebook_tools/rust_conformance.d/`). Le portage Rust du carnet 01 y
déclare deux approximations : un flux `zlib` valide mais qui ne compresse pas, et un `lzma`
recopié, qui garantit l'inversibilité sans reproduire le codage. Le carnet teste cette
inversibilité, pas le taux de compression.

## Approfondissements — Composition et décision

La série n'a pas encore de carnets d'approfondissement repérés par une lettre. Les
prolongements passent par les exercices de fin de carnet et par le pas suivant que le carnet
01 annonce.

- **Composer exige des garde-fous** : le carnet 01 montre un plan incomplet rejeté par la
  vérification de complétude, puis une découverte divergente arrêtée par la safety bound.
- **La connaissance s'amortit** : une politique découverte une fois se rejoue à coût nul
  d'inférence ; le carnet 01 reprend pour cela les primitives de
  [`Compression-07b`](../../SciencesCalcul/Informatique/Compression/Compression-07b-Triage-LLM-Semantic-Kernel-Python.ipynb),
  en copie pédagogique déclarée.
- **La perception comme choix** : le carnet 02 oppose capteur par capteur la politique qui
  achète tout à celle qui n'achète que ce qui vaut son prix, et s'arrête sur l'absence de
  gain.
- **Le pas suivant** : extraire les primitives du carnet 01 dans un module importable, puis
  composer avec elles un second système — l'objet de l'[EPIC #26930](https://github.com/jsboige/CoursIA/issues/26930).

## Progression

Le carnet 02 suppose la boucle posée par le carnet 01 ; le carnet 03 reprend l'interface
`Cerveau` et le catalogue amorti du carnet 01 pour y brancher un cerveau LLM. Dans une autre
langue, lire les carnets 01 et 02 dans cette langue : chaque version porte l'intégralité du
contenu. Le carnet 03 est en Python pour l'instant. Le carnet 04 suppose la boucle du
carnet 01 ; il se lit en Python seul.

## Liens avec les séries existantes

La [page des projets cross-séries](../README.md) rattache ce projet aux séries Search,
SymbolicAI, GenAI, ML et Compression : la boucle y mobilise la perception, le raisonnement
symbolique, la recherche et le rejeu d'une politique amortie.

> **Position du projet.** C'est une **méthode transversale**, pas une application de
> domaine : elle ne résout pas un problème métier, elle montre comment **combiner** des
> concepts déjà vus dans plusieurs séries pour construire un système d'agents. C'est ce qui
> le distingue des [case studies](../../CaseStudies/) (domaine-ancrées) et des projets
> [`matching-cv`](../matching-cv/) / [`socle-metadata-driven`](../socle-metadata-driven/)
> de ce répertoire.

## Installation

- **Python** : version 3.10 ou plus ; noyau `python3`. Les carnets 01 et 02 n'utilisent que la
  bibliothèque standard. Le carnet 03 ajoute `semantic-kernel` et `openai`, et lit l'endpoint
  vLLM configuré dans `MyIA.AI.Notebooks/GenAI/.env` : sans endpoint joignable, il s'arrête dès
  la section 2 au lieu de simuler le cerveau LLM. Le carnet 04 suppose en plus
  `semantic_kernel`, `openai`, `httpx` et `matplotlib`, et un modèle servi par Ollama (par
  défaut `http://localhost:11434/v1`, modèle `qwen2.5:7b`, surchargeables par `OLLAMA_BASE`
  et `OLLAMA_MODEL`).
- **C#** : jumeaux à ouvrir sous .NET Interactive ; noyau `.net-csharp`.
- **Rust** : noyau `rust`.

## Pour aller plus loin

- [`Compression-07b`](../../SciencesCalcul/Informatique/Compression/Compression-07b-Triage-LLM-Semantic-Kernel-Python.ipynb) :
  le carnet d'où le carnet 01 reprend ses primitives.
- [EPIC #26930](https://github.com/jsboige/CoursIA/issues/26930) : systèmes agentiques
  composables, perception → action et aller-retour avec les séries pédagogiques.
