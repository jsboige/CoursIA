# Recipe-Maker — Générateur de recettes

[← CaseStudies](../README.md) | [↑ GenAI](../../README.md)

Cas d'étude d'un générateur automatisé de recettes culinaires : des agents IA orchestrent la composition d'une recette et la rendent en PDF. Le carnet français [CaseStudy-02-receipe_maker-Python](CaseStudy-02-receipe_maker-Python.ipynb) et son jumeau anglais [CaseStudy-02-receipe_maker-Python_en](CaseStudy-02-receipe_maker-Python_en.ipynb) · [jumeau C#](CaseStudy-02-receipe_maker-Python_en-CSharp.ipynb) partagent la même mécanique, en deux langues.

## Comment lire ce README — Découverte

Le dépôt propose plusieurs vitesses de lecture : [choisir sa vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture). La table ci-dessous présente les deux versions du carnet ; l'approfondissement détaille la chaîne d'agents et le rendu PDF ; les prérequis listent les dépendances à installer.

## Parcours principal — Découverte

| # | Notebook | Ce qu'on y apprend | Public | Pour approfondir |
|---|----------|-------------------|--------|------------------|
| 1 | [CaseStudy-02-receipe_maker-Python](CaseStudy-02-receipe_maker-Python.ipynb) | Composer une recette avec des agents IA (Semantic Kernel + OpenAI) et la rendre en PDF (reportlab, relecture pypdf). | Intermédiaire | [Agents et PDF](#agents-et-pdf) |
| 2 | [CaseStudy-02-receipe_maker-Python_en](CaseStudy-02-receipe_maker-Python_en.ipynb) | La même chaîne d'agents, en anglais : orchestration, composition de la recette et export PDF. | Intermédiaire | [Agents et PDF](#agents-et-pdf) |

## Approfondissements — Pratique

### Distinguer une recette prête d’un PDF écrit

`submit_recipe` enregistre la recette et active `ready_to_generate` ; ce drapeau indique que l’export peut commencer. La règle d’arrêt lit plutôt `pdf_path`, renseigné par le plugin d’export après l’écriture. Le carnet vérifie ensuite l’existence du PDF sur le disque : l’état de préparation, le chemin annoncé et le fichier observable sont trois faits distincts.

### Agents et PDF

Le carnet orchestre la génération de la recette avec **Semantic Kernel** (agents) sur les modèles **OpenAI**, puis matérialise le résultat en document : **reportlab** produit le PDF et **pypdf** le relit pour en vérifier le contenu. La chaîne va de la demande utilisateur à un PDF de recette relecture à l'appui — un exemple compact d'agentique appliquée à un domaine concret.

## Installation et limites — Pratique

```bash
pip install openai semantic-kernel python-dotenv pydantic reportlab pypdf
```

Les carnets appellent l'API OpenAI : la clé doit être fournie (par exemple via `python-dotenv`), et la génération dépend de la disponibilité du service.

## Ressources — Référence

- [CaseStudies](../README.md)
- [Série GenAI](../../README.md)

---

*Projet étudiant - Janvier 2026*
