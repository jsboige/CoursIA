# Journée 2 — Agents pour l'analyse documentaire

[← 06-Agents-de-Donnees (track)](../README.md) | [← Journée 1](../Day1-Foundations/Labs/README.md) | [Journée 3 →](../Day3-Data-Agents/README.md)

La **Journée 2** opère le basculement central du workshop : de l'écriture du code data science à l'**orchestration d'un LLM**. On y traite deux tâches documentaires — l'analyse d'un appel d'offres et le pré-screening de CVs fictifs — où le modèle extrait une information structurée à partir d'un texte libre, tout en gardant l'humain dans la boucle pour la validation.

Le mot « agent » du titre est à prendre au sens large. Les Labs 2 et 3 construisent des **chaînes LCEL** (`prompt | llm`) : le chemin est écrit d'avance, le modèle remplit chaque étape mais ne choisit pas ses actions. Ce choix appartient à l'agent au sens strict, que le [Lab 6](../Day3-Data-Agents/Labs/Lab6-First-Agent/README.md) construit à la Journée 3.

## Labs

| Lab | Sujet | Concept-phare |
|-----|-------|---------------|
| [Lab 2 — RFP Analysis](Labs/Lab2-RFP-Analysis/Lab2-RFP-Analysis.ipynb) | d'un appel d'offres à une proposition de PoC | deux chaînes enchaînées : extraire les besoins, puis rédiger la proposition |
| [Lab 3 — CV Screening](Labs/Lab3-CV-Screening/AgD-03-CV-Screening-Python.ipynb) | pré-qualifier des candidats avec l'IA | le même motif appliqué à une grille de notation de CVs contre une offre |

## Prérequis

- Avoir suivi la [Journée 1](../Day1-Foundations/Labs/README.md) (Pandas, Matplotlib, régression linéaire).
- **LangChain** + clé API OpenAI dans la variable d'environnement `OPENAI_API_KEY` (les labs 2 et 3 appellent un LLM).

## Suite

La [Journée 3](../Day3-Data-Agents/README.md) revient d'abord aux données, nettoyage puis visualisation et modélisation écrits à la main (Labs 4 et 5), avant de construire le premier agent au sens strict (Lab 6) et l'agent d'analyse de données (Lab 7).
