# Lab 2 : De l'appel d'offres à la proposition de PoC

**Objectif :** Utiliser un LLM, orchestré par LangChain, pour lire un appel d'offre (RFP), en extraire les points clés et générer une ébauche de proposition technique.

Ce laboratoire ouvre la **Journée 2** sur l'IA appliquée à la pré-vente. Il ne construit pas encore un agent : il enchaîne deux **chaînes LCEL** (`prompt | llm`), l'une qui extrait les besoins du texte libre, l'autre qui rédige la proposition à partir de cette extraction. Le pas est volontaire. Avant de laisser un modèle choisir ses actions (Labs 6 et 7), on apprend à lui faire produire une sortie structurée et relisible, en gardant l'humain dans la boucle pour la validation finale.

## Objectifs d'apprentissage

À la fin de ce lab, vous saurez :

1. Écrire un prompt paramétré (`ChatPromptTemplate`) et le relier au modèle par l'opérateur `|` de LCEL
2. Extraire automatiquement des informations structurées d'un texte libre
3. Générer une proposition technique basée sur les besoins identifiés
4. Chaîner plusieurs appels LLM dans un pipeline reproductible (température nulle)

Les exercices font estimer un budget, comparer deux appels d'offres et écrire une chaîne d'extraction personnalisée.

## Données fournies

- `appel_offre.txt` : exemple d'appel d'offre pour un projet data/IA, format libre représentatif des RFP réels.

## Prérequis

- [Lab 1 (Day 1)](../../../Day1-Foundations/Labs/README.md) : bases Pandas et Matplotlib, première régression linéaire
- Paquets du track : `pip install -r requirements.txt` depuis [`06-Agents-de-Donnees`](../../../README.md)
- Clé API OpenAI dans la variable d'environnement `OPENAI_API_KEY` (le carnet utilise `gpt-5-mini` par défaut) ; ne jamais l'écrire dans le carnet ni la committer

## Notebook

- [Lab2-RFP-Analysis.ipynb](Lab2-RFP-Analysis.ipynb) - notebook étudiant, committé avec les sorties de son exécution (version exécutée de référence)

## Navigation

[<- Index 06-Agents-de-Donnees](../../../README.md) | [Lab 1 (Day 1) <<](../../../Day1-Foundations/Labs/README.md) | [>> Lab 3](../Lab3-CV-Screening/README.md)
