# Atelier 6 — L'agent a-t-il vraiment calculé la racine de 256 ?

[← Atelier 5 — La classification](../Lab5-Viz-ML/README.md) · [↑ Agents de données](../../../README.md) · [Atelier 7 — L'analyse de données →](../Lab7-Data-Analysis-Agent/README.md)

La réponse est 16. Un modèle de langage peut la donner de mémoire. Une fonction Python peut aussi la calculer. À la seule lecture de la réponse affichée par le carnet, sauriez-vous dire lequel des deux a fait le travail ?

Dans les ateliers [2](../../../Day2-Document-Agents/Labs/Lab2-RFP-Analysis/README.md) et [3](../../../Day2-Document-Agents/Labs/Lab3-CV-Screening/README.md), vous décidiez à l'avance de la suite des opérations. Ici, vous écrivez une fonction et vous laissez au modèle le choix de l'appeler. Une opération familière permet de prêter attention à ce choix. C'est le pivot de la journée 3 : à l'[atelier 5](../Lab5-Viz-ML/README.md), vous écriviez l'analyse à la main ; ici, vous passez du côté de l'orchestrateur, avec un agent qui peut **raisonner**, **choisir** des actions et **itérer**.

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture). Partez de la fonction de calcul. Si vous connaissez déjà les outils de LangChain, passez à [la trace de l'appel](#de-la-question-au-dernier-message). Pour explorer le rôle de la consigne, essayez de faire varier les appels sans changer le résultat.

## Parcours principal — Licence

| # | Notebook | Ce qu'on y apprend | Public | Pour approfondir |
|---|---|---|---|---|
| 06 | [Construire un premier agent](AgD-06-First-Agent-Python.ipynb) | Décrire un outil, assembler une boucle ReAct avec LangGraph et savoir que la trajectoire des appels est conservée dans `result["messages"]`. | Fonctions Python et chaînes LangChain ; dans le parcours, l'atelier 5 (bases du machine learning) précède | [Inspecter les messages](#de-la-question-au-dernier-message) |

`calculer_racine_carree` reçoit un nombre et renvoie le résultat de `math.sqrt`. Le décorateur `@tool` expose au modèle le nom de la fonction, la description tirée de sa documentation et l'argument attendu. Une description assez précise pour permettre un choix devient une partie de l'interface.

## Approfondissements — Licence avancée

### De la question au dernier message

L'agent réunit quatre composants : le **LLM**, les **Outils**, le **Prompt** et l'**Exécuteur**. Ici, l'exécuteur est le graphe ReAct que construit `create_react_agent` de LangGraph, et le prompt est un `ChatPromptTemplate`. Son message système invite le modèle à utiliser les outils disponibles. `MessagesPlaceholder` insère la conversation dans la consigne. À partir du modèle, de cette consigne et de la liste des outils, `create_react_agent` construit un graphe d'exécution. Si le modèle demande un calcul, le graphe appelle la fonction et rend son résultat au modèle, qui peut poursuivre ou conclure.

La cellule de démonstration affiche uniquement `result["messages"][-1].content`. Pour savoir ce qui a précédé la réponse, examinez la suite complète après l'appel.

```python
for message in result["messages"]:
    print(message.type, getattr(message, "tool_calls", []), message.content)
```

Cherchez une demande qui nomme l'outil et porte son argument, puis un message de type `tool` qui rapporte la valeur obtenue. La sortie publiée permet de vérifier la réponse finale. Elle laisse ouverte la question de l'appel.

## Installation — tous niveaux

Avec Python 3.10 ou plus récent, installez les [dépendances de la série](../../../requirements.txt). Les appels à `gpt-5-mini` utilisent `OPENAI_API_KEY` dans l'environnement du noyau. La lecture des sorties reste possible sans clé.

Le carnet emploie `langgraph.prebuilt.create_react_agent` et masque les avertissements de dépréciation. Pour adapter l'exemple à LangChain 1, consultez la note de migration vers `langchain.agents.create_agent` qui suit la construction du graphe.

## Pour aller plus loin — Recherche

Les exercices à compléter ajoutent une conversion de température, des statistiques descriptives et une fonction de puissance. L'un d'eux modifie aussi le message système. Gardez la question fixe et comparez deux consignes. Observez séparément l'exactitude de la réponse et les appels effectués.

## Ressources — tous niveaux

[La boucle ReAct](https://arxiv.org/abs/2210.03629) · [L'apprentissage du recours aux outils](https://arxiv.org/abs/2302.04761) · [Lire les appels d'un agent analyste](../Lab7-Data-Analysis-Agent/README.md)
