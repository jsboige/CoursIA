# Lab 3 : Pré-qualifier des Candidats avec l'IA

**Objectif :** Utiliser un LLM, orchestré par LangChain, pour analyser, noter et résumer des CVs par rapport à une offre d'emploi.

Ce laboratoire reprend le motif du [Lab 2](../Lab2-RFP-Analysis/README.md), une chaîne LCEL `prompt | llm`, et l'applique à un autre cas concret de l'avant-vente / RH : le **screening de candidatures**. L'objectif est de transformer des CVs non structurés en une grille de scoring exploitable, en gardant l'humain dans la boucle pour la décision finale. Les CVs fournis sont fictifs.

## Objectifs d'apprentissage

À la fin de ce lab, vous saurez :

1. Utiliser un LLM pour analyser des documents non structurés (CVs en texte libre)
2. Comparer plusieurs documents à une référence commune (offre d'emploi)
3. Noter l'adéquation candidat / offre selon des critères explicites
4. Générer un résumé actionnable pour le recruteur

Les exercices font écrire une grille d'analyse à cinq critères, générer un email de retour personnalisé et classer automatiquement plusieurs candidats.

## Données fournies

- `offre_datascience.txt` : offre d'emploi de référence (Data Scientist)
- `cv_candidat_A.txt`, `cv_candidat_B.txt` : deux CVs fictifs à comparer

## Prérequis

- [Lab 2 (RFP)](../Lab2-RFP-Analysis/README.md) : même motif LCEL et même extraction structurée
- Clé API OpenAI dans la variable d'environnement `OPENAI_API_KEY`, comme au Lab 2

## Notebook

- [AgD-03-CV-Screening-Python.ipynb](AgD-03-CV-Screening-Python.ipynb) - notebook étudiant, committé avec les sorties de son exécution (version exécutée de référence)

## Navigation

[<- Index 06-Agents-de-Donnees](../../../README.md) | [Lab 2 <<](../Lab2-RFP-Analysis/README.md) | [>> Lab 4](../../../Day3-Data-Agents/Labs/Lab4-DataWrangling/README.md)
